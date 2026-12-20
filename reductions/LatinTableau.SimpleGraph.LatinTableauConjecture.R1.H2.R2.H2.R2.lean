import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2
import Mathlib

-- Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R2.H2.R2 of step LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R2.H2
-- Credit: @ChenEdward18

/-
Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R2.H2.R2:
proves CDS-colorability for two major infinite families of Young diagrams with at least four
distinct positive row lengths (strictly extending the peer-reviewed literature boundary of wide
3-row-length Young diagrams):
1. All square-containing Young diagrams (and their transposes) for arbitrary number of distinct
   positive row lengths s >= 1 (`cdsColorable_of_minRowLen_ge_colLen`).
2. All wide 4-row-length Young diagrams (and their transposes, `cdsColorable_of_wide_4step`),
   via a general s-step interval-matrix realization theorem (`cdsColorable_of_wide_interval_matrix`),
   a capacitated bipartite matrix theorem from Hall's marriage theorem (`exists_matrix_of_cut_cond`),
   a universal Layer-0 zero-elimination lemma, and a 3-integer octahedral existence theorem.

Remaining open split of R1.H2.R2.H2:
- H1: Young diagrams with exactly four distinct positive row lengths such that neither the diagram
      nor its transpose is wide.
- H2: Young diagrams with at least five distinct positive row lengths such that neither the diagram
      nor its transpose contains a full square of side equal to its height.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2

open SimpleGraph BigOperators
open OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2

/- ### 1. Universal wide coloring criterion and square-containing theorem (all s >= 1) -/

private theorem adj_iff (μ : YoungDiagram) (x y : μ.Cell) :
    μ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
  change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
    (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
  grind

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

private theorem ncard_colLen_cut_eq (μ : YoungDiagram) (k : ℕ) :
    k * μ.colLen k + {x : μ.Cell | μ.colLen k ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard =
      ∑ t ∈ Finset.range k, μ.colLen t := by
  classical
  let S : Finset μ.Cell := Finset.univ.filter (fun x : μ.Cell => x.val.2 < k)
  let A : Finset μ.Cell := Finset.univ.filter (fun x : μ.Cell => x.val.1 < μ.colLen k ∧ x.val.2 < k)
  let B : Finset μ.Cell := Finset.univ.filter (fun x : μ.Cell => μ.colLen k ≤ x.val.1)
  have hB_lt : ∀ x ∈ B, x.val.2 < k := by
    intro x hx
    have hge : μ.colLen k ≤ x.val.1 := (Finset.mem_filter.mp hx).2
    by_contra hnot
    have hmem : (μ.colLen k, k) ∈ μ := μ.up_left_mem hge (Nat.le_of_not_lt hnot) x.property
    have hlt : μ.colLen k < μ.colLen k := YoungDiagram.mem_iff_lt_colLen.mp hmem
    omega
  have hS_eq : S = A ∪ B := by
    ext x
    simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_cases h1 : x.val.1 < μ.colLen k
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr (by omega)
    · rintro (⟨_, h2⟩ | hge)
      · exact h2
      · exact hB_lt x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [A, B, Finset.mem_filter] at hx hy
    omega
  have hA_card : A.card = k * μ.colLen k := by
    have hbij : A.card = (Finset.univ : Finset (Fin k × Fin (μ.colLen k))).card := by
      refine Finset.card_bij (fun x hx =>
          (⟨x.val.2, (Finset.mem_filter.mp hx).2.2⟩, ⟨x.val.1, (Finset.mem_filter.mp hx).2.1⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x _ y _ hxy
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
        exact Subtype.ext (Prod.ext hxy.2 hxy.1)
      · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ _
        have hmem : (i, j) ∈ μ := by
          have hk_mem : (i, k) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi
          exact μ.up_left_mem le_rfl (by omega) hk_mem
        refine ⟨⟨(i, j), hmem⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩
    rw [hbij]
    simp
  have hS_card : S.card = ∑ t ∈ Finset.range k, μ.colLen t := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : μ.Cell => x.val.2) (t := Finset.range k)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htk : t < k := Finset.mem_range.mp ht
    rw [← Finset.card_range (μ.colLen t)]
    refine Finset.card_bij (fun (x : μ.Cell) _ => x.val.1) ?_ ?_ ?_
    · intro x hx
      have hxt : x.val.2 = t := (Finset.mem_filter.mp hx).2
      have hmem : (x.val.1, t) ∈ μ := by rw [← hxt]; exact x.property
      exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp hmem)
    · intro x hx y hy hxy
      have hxt : x.val.2 = t := (Finset.mem_filter.mp hx).2
      have hyt : y.val.2 = t := (Finset.mem_filter.mp hy).2
      exact Subtype.ext (Prod.ext hxy (hxt.trans hyt.symm))
    · intro i hi
      have hmem : (i, t) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)
      refine ⟨⟨(i, t), hmem⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩, rfl⟩
  have hB_ncard : {x : μ.Cell | μ.colLen k ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard = B.card := by
    have hset : ({x : μ.Cell | μ.colLen k ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) = (B : Set μ.Cell) := by
      ext x
      simp [B]
    rw [hset, Set.ncard_coe_finset]
  rw [hB_ncard, ← hA_card, ← Finset.card_union_of_disjoint hdisj, ← hS_eq, hS_card]

theorem cdsColorable_of_colLen_coloring (μ : YoungDiagram)
    (C : μ.toSimpleGraph.Coloring ℕ)
    (hcard : ∀ t : ℕ, (C.colorClass t).ncard = μ.colLen t) :
    μ.toSimpleGraph.CDSColorable := by
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  have hsum : (∑ t < k, (C.colorClass t).ncard) = ∑ t ∈ Finset.range k, μ.colLen t := by
    rw [Nat.Iio_eq_range]
    exact Finset.sum_congr rfl fun t _ => hcard t
  rw [hsum, ← ncard_colLen_cut_eq μ k]
  simpa only [add_zero] using ncard_iUnion_le_cut μ (μ.colLen k) 0 k f hf

theorem cdsColorable_of_minRowLen_ge_colLen (μ : YoungDiagram)
    (hsq : ∀ i : ℕ, i < μ.colLen 0 → μ.colLen 0 ≤ μ.rowLen i) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let C : μ.toSimpleGraph.Coloring ℕ :=
    Coloring.mk (fun x => (x.val.1 + x.val.2) % μ.rowLen x.val.1) (by
      intro x y hxy heq
      rw [adj_iff] at hxy
      rcases hxy with ⟨hne, hrow | hcol⟩
      · have hx : x.val.2 < μ.rowLen x.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp x.property
        have hy : y.val.2 < μ.rowLen y.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp y.property
        rw [hrow] at hx heq
        have hj : x.val.2 = y.val.2 := mod_add_inj_nat hx hy heq
        exact hne (Subtype.ext (Prod.ext hrow hj))
      · have hne1 : x.val.1 ≠ y.val.1 := fun h1 => hne (Subtype.ext (Prod.ext h1 hcol))
        have aux : ∀ a b : μ.Cell, a.val.2 = b.val.2 → a.val.1 < b.val.1 →
            (a.val.1 + a.val.2) % μ.rowLen a.val.1 ≠ (b.val.1 + b.val.2) % μ.rowLen b.val.1 := by
          intro a b hab hlt hmod
          have haR : a.val.1 < μ.colLen 0 :=
            YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le a.val.2) a.property)
          have hbR : b.val.1 < μ.colLen 0 :=
            YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le b.val.2) b.property)
          have hRa : μ.colLen 0 ≤ μ.rowLen a.val.1 := hsq a.val.1 haR
          have hRb : μ.colLen 0 ≤ μ.rowLen b.val.1 := hsq b.val.1 hbR
          have hba : μ.rowLen b.val.1 ≤ μ.rowLen a.val.1 := μ.rowLen_anti a.val.1 b.val.1 (by omega)
          have hjb : b.val.2 < μ.rowLen b.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp b.property
          have hsimp (u L : ℕ) (hu : u < 2 * L) :
              u % L = if u < L then u else u - L := by
            split_ifs with h1
            · exact Nat.mod_eq_of_lt h1
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsimp (a.val.1 + a.val.2) (μ.rowLen a.val.1) (by omega),
              hsimp (b.val.1 + b.val.2) (μ.rowLen b.val.1) (by omega)] at hmod
          split_ifs at hmod <;> omega
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact aux x y hcol hlt heq
        · exact aux y x hcol.symm hgt heq.symm)
  refine cdsColorable_of_colLen_coloring μ C fun t => ?_
  let F : Finset μ.Cell := Finset.univ.filter (fun x : μ.Cell => C x = t)
  have hset : C.colorClass t = (F : Set μ.Cell) := by
    ext x; simp [F, SimpleGraph.Coloring.colorClass]
  rw [hset, Set.ncard_coe_finset]
  have hcard : F.card = (Finset.range (μ.colLen t)).card := by
    refine Finset.card_bij (fun x _ => x.val.1) ?_ ?_ ?_
    · intro x hx
      have hCx : (x.val.1 + x.val.2) % μ.rowLen x.val.1 = t := (Finset.mem_filter.mp hx).2
      have hpos : 0 < μ.rowLen x.val.1 :=
        Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp x.property)
      have hlt : t < μ.rowLen x.val.1 := by
        rw [← hCx]; exact Nat.mod_lt _ hpos
      have hmem : (x.val.1, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp hmem)
    · intro x hx y hy hxy
      have hCx : (x.val.1 + x.val.2) % μ.rowLen x.val.1 = t := (Finset.mem_filter.mp hx).2
      have hCy : (y.val.1 + y.val.2) % μ.rowLen y.val.1 = t := (Finset.mem_filter.mp hy).2
      have hxj : x.val.2 < μ.rowLen x.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp x.property
      have hyj : y.val.2 < μ.rowLen y.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp y.property
      rw [hxy] at hCx hxj
      exact Subtype.ext (Prod.ext hxy (mod_add_inj_nat hxj hyj (hCx.trans hCy.symm)))
    · intro i hi
      have hmem_t : (i, t) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)
      have ht_lt : t < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem_t
      have hiR : i < μ.colLen 0 :=
        YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le t) hmem_t)
      have hi_le : i < μ.rowLen i := by have := hsq i hiR; omega
      let j : ℕ := if i ≤ t then t - i else t + μ.rowLen i - i
      have hj_lt : j < μ.rowLen i := by simp only [j]; split_ifs <;> omega
      have hj_mod : (i + j) % μ.rowLen i = t := by
        simp only [j]
        split_ifs with hle
        · have heq : i + (t - i) = t := by omega
          rw [heq, Nat.mod_eq_of_lt ht_lt]
        · have heq : i + (t + μ.rowLen i - i) = t + μ.rowLen i := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
      refine ⟨⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr hj_lt⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_mod⟩
  rw [hcard, Finset.card_range]

/- ### 2. Capacitated bipartite matrix existence theorem via Mathlib Hall -/

theorem exists_matrix_of_cut_cond {m n : ℕ}
    (a : Fin m → ℕ) (b : Fin n → ℕ) (C : Fin m → Fin n → ℕ)
    (hsum : ∑ i : Fin m, a i = ∑ j : Fin n, b j)
    (hcut : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      ∑ i ∈ I, a i + ∑ j ∈ J, b j ≤ ∑ i : Fin m, a i + ∑ i ∈ I, ∑ j ∈ J, C i j) :
    ∃ X : Fin m → Fin n → ℕ,
      (∀ i j, X i j ≤ C i j) ∧
      (∀ i, ∑ j : Fin n, X i j = a i) ∧
      (∀ j, ∑ i : Fin m, X i j = b j) := by
  classical
  have hcol_le : ∀ j : Fin n, b j ≤ ∑ i : Fin m, C i j := by
    intro j
    have h := hcut Finset.univ {j}
    simp only [Finset.sum_singleton] at h
    omega
  let s : Fin n → ℕ := fun j => (∑ i : Fin m, C i j) - b j
  let U := ((i : Fin m) × Fin (a i)) ⊕ ((j : Fin n) × Fin (s j))
  let V := (i : Fin m) × (j : Fin n) × Fin (C i j)
  let t : U → Finset V := fun u =>
    match u with
    | Sum.inl ⟨i, _⟩ => Finset.univ.filter (fun v : V => v.1 = i)
    | Sum.inr ⟨j, _⟩ => Finset.univ.filter (fun v : V => v.2.1 = j)
  have hHall : ∀ S : Finset U, S.card ≤ (S.biUnion t).card := by
    intro S
    let I : Finset (Fin m) := Finset.univ.filter (fun i => ∃ x : Fin (a i), Sum.inl ⟨i, x⟩ ∈ S)
    let J : Finset (Fin n) := Finset.univ.filter (fun j => ∃ y : Fin (s j), Sum.inr ⟨j, y⟩ ∈ S)
    let S_all : Finset U := Finset.univ.filter (fun u : U =>
      match u with
      | Sum.inl ⟨i, _⟩ => i ∈ I
      | Sum.inr ⟨j, _⟩ => j ∈ J)
    have hS_sub : S ⊆ S_all := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases u with
      | inl p => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hu⟩
      | inr q => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, hu⟩
    have hS_all_card : S_all.card = (∑ i ∈ I, a i) + ∑ j ∈ J, s j := by
      let Lset : Finset U := Finset.univ.filter (fun u : U =>
        match u with | Sum.inl ⟨i, _⟩ => i ∈ I | Sum.inr _ => False)
      let Rset : Finset U := Finset.univ.filter (fun u : U =>
        match u with | Sum.inl _ => False | Sum.inr ⟨j, _⟩ => j ∈ J)
      have hunion : S_all = Lset ∪ Rset := by
        ext u; cases u <;> simp [S_all, Lset, Rset]
      have hdisj : Disjoint Lset Rset := by
        refine Finset.disjoint_left.mpr fun u hu hv => ?_
        cases u <;> simp [Lset, Rset] at hu hv
      have hLcard : Lset.card = ∑ i ∈ I, a i := by
        have hbi : Lset.card = (I.sigma (fun i => (Finset.univ : Finset (Fin (a i))))).card := by
          refine Finset.card_bij (fun u hu =>
              match u, hu with
              | Sum.inl p, _ => p
              | Sum.inr _, hu => by simp [Lset] at hu)
            ?_ ?_ ?_
          · intro u hu; cases u with
            | inl p => exact Finset.mem_sigma.mpr ⟨by simpa [Lset] using hu, Finset.mem_univ _⟩
            | inr _ => simp [Lset] at hu
          · intro u1 h1 u2 h2 heq; cases u1 <;> cases u2
            · exact congrArg Sum.inl heq
            · simp [Lset] at h2
            · simp [Lset] at h1
            · simp [Lset] at h1
          · rintro ⟨i, x⟩ hp
            refine ⟨Sum.inl ⟨i, x⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hp).1⟩
        rw [hbi, Finset.card_sigma]
        simp
      have hRcard : Rset.card = ∑ j ∈ J, s j := by
        have hbi : Rset.card = (J.sigma (fun j => (Finset.univ : Finset (Fin (s j))))).card := by
          refine Finset.card_bij (fun u hu =>
              match u, hu with
              | Sum.inr q, _ => q
              | Sum.inl _, hu => by simp [Rset] at hu)
            ?_ ?_ ?_
          · intro u hu; cases u with
            | inr q => exact Finset.mem_sigma.mpr ⟨by simpa [Rset] using hu, Finset.mem_univ _⟩
            | inl _ => simp [Rset] at hu
          · intro u1 h1 u2 h2 heq; cases u1 <;> cases u2
            · simp [Rset] at h1
            · simp [Rset] at h1
            · simp [Rset] at h2
            · exact congrArg Sum.inr heq
          · rintro ⟨j, y⟩ hq
            refine ⟨Sum.inr ⟨j, y⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hq).1⟩
        rw [hbi, Finset.card_sigma]
        simp
      rw [hunion, Finset.card_union_of_disjoint hdisj, hLcard, hRcard]
    let V_hit : Finset V := Finset.univ.filter (fun v : V => v.1 ∈ I ∨ v.2.1 ∈ J)
    have hV_sub : V_hit ⊆ S.biUnion t := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with hi | hj
      · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_biUnion.mpr ⟨Sum.inl ⟨v.1, x⟩, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_biUnion.mpr ⟨Sum.inr ⟨v.2.1, y⟩, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hV_card : V_hit.card =
        (∑ j ∈ J, ∑ i : Fin m, C i j) + ∑ i ∈ I, ∑ j ∈ Jᶜ, C i j := by
      let V1 : Finset V := Finset.univ.filter (fun v : V => v.2.1 ∈ J)
      let V2 : Finset V := Finset.univ.filter (fun v : V => v.1 ∈ I ∧ v.2.1 ∉ J)
      have hunion : V_hit = V1 ∪ V2 := by
        ext v; simp only [V_hit, V1, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint V1 V2 := by
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        simp only [V1, V2, Finset.mem_filter] at h1 h2
        exact h2.2.2 h1.2
      have hV1 : V1.card = ∑ j ∈ J, ∑ i : Fin m, C i j := by
        have hbi : V1.card = ((J ×ˢ (Finset.univ : Finset (Fin m))).sigma
            (fun p => (Finset.univ : Finset (Fin (C p.2 p.1))))).card := by
          refine Finset.card_bij (fun v _ => ⟨(v.2.1, v.1), v.2.2⟩) ?_ ?_ ?_
          · intro v hv
            exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩,
              Finset.mem_univ _⟩
          · rintro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ heq
            cases heq; rfl
          · rintro ⟨⟨j, i⟩, k⟩ hp
            refine ⟨⟨i, j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp (Finset.mem_sigma.mp hp).1).1⟩, rfl⟩
        rw [hbi, Finset.card_sigma, Finset.sum_product]
        simp
      have hV2 : V2.card = ∑ i ∈ I, ∑ j ∈ Jᶜ, C i j := by
        have hbi : V2.card = ((I ×ˢ Jᶜ).sigma
            (fun p => (Finset.univ : Finset (Fin (C p.1 p.2))))).card := by
          refine Finset.card_bij (fun v _ => ⟨(v.1, v.2.1), v.2.2⟩) ?_ ?_ ?_
          · intro v hv
            have h := (Finset.mem_filter.mp hv).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_compl.mpr h.2⟩,
              Finset.mem_univ _⟩
          · rintro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ heq
            cases heq; rfl
          · rintro ⟨⟨i, j⟩, k⟩ hp
            have hmem := Finset.mem_product.mp (Finset.mem_sigma.mp hp).1
            refine ⟨⟨i, j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, Finset.mem_compl.mp hmem.2⟩, rfl⟩
        rw [hbi, Finset.card_sigma, Finset.sum_product]
        simp
      rw [hunion, Finset.card_union_of_disjoint hdisj, hV1, hV2]
    have hs_sum : (∑ j ∈ J, s j) + ∑ j ∈ J, b j = ∑ j ∈ J, ∑ i : Fin m, C i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hcol_le j
      simp only [s]; omega
    have hb_comp : (∑ j ∈ J, b j) + ∑ j ∈ Jᶜ, b j = ∑ i : Fin m, a i := by
      rw [Finset.sum_add_sum_compl, ← hsum]
    have hcut_IJc := hcut I Jᶜ
    have hS_le : S.card ≤ S_all.card := Finset.card_le_card hS_sub
    have hV_le : V_hit.card ≤ (S.biUnion t).card := Finset.card_le_card hV_sub
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcardU : Fintype.card U = ∑ i : Fin m, ∑ j : Fin n, C i j := by
    simp only [U, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    have hs_all : (∑ j : Fin n, s j) + ∑ j : Fin n, b j = ∑ j : Fin n, ∑ i : Fin m, C i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hcol_le j; simp only [s]; omega
    rw [Finset.sum_comm] at hs_all
    omega
  have hcardV : Fintype.card V = ∑ i : Fin m, ∑ j : Fin n, C i j := by
    simp only [V, Fintype.card_sigma, Fintype.card_fin]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcardU.trans hcardV.symm⟩
  let X : Fin m → Fin n → ℕ := fun i j =>
    (Finset.univ.filter (fun x : Fin (a i) => (f (Sum.inl ⟨i, x⟩)).2.1 = j)).card
  have hf_row : ∀ (i : Fin m) (x : Fin (a i)), (f (Sum.inl ⟨i, x⟩)).1 = i := by
    intro i x
    have hmem := hf_mem (Sum.inl ⟨i, x⟩)
    simpa [t] using hmem
  have hf_col : ∀ (j : Fin n) (y : Fin (s j)), (f (Sum.inr ⟨j, y⟩)).2.1 = j := by
    intro j y
    have hmem := hf_mem (Sum.inr ⟨j, y⟩)
    simpa [t] using hmem
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i j
    have hle : X i j ≤ (Finset.univ.filter (fun v : V => v.1 = i ∧ v.2.1 = j)).card := by
      refine Finset.card_le_card_of_injOn (fun x => f (Sum.inl ⟨i, x⟩)) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hf_row i x, hx⟩
      · intro x1 _ x2 _ heq
        have h := hf_inj heq
        cases h; rfl
    have hCcard : (Finset.univ.filter (fun v : V => v.1 = i ∧ v.2.1 = j)).card = C i j := by
      have hbi : (Finset.univ.filter (fun v : V => v.1 = i ∧ v.2.1 = j)).card =
          (Finset.univ : Finset (Fin (C i j))).card := by
        refine Finset.card_bij (fun v hv =>
            let h := (Finset.mem_filter.mp hv).2
            h.1 ▸ h.2 ▸ v.2.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · rintro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
          rcases (Finset.mem_filter.mp h1).2 with ⟨rfl, rfl⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨rfl, rfl⟩
          dsimp only at heq; exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq heq)))
        · intro k _
          exact ⟨⟨i, j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
      rw [hbi, Finset.card_univ, Fintype.card_fin]
    omega
  · intro i
    rw [← Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin (a i) => (f (Sum.inl ⟨i, x⟩)).2.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp
  · intro j
    let Vj : Finset V := Finset.univ.filter (fun v : V => v.2.1 = j)
    let Uj : Finset U := Finset.univ.filter (fun u : U => (f u).2.1 = j)
    have hVj_card : Vj.card = ∑ i : Fin m, C i j := by
      have hbi : Vj.card = ((Finset.univ : Finset (Fin m)).sigma
          (fun i => (Finset.univ : Finset (Fin (C i j))))).card := by
        refine Finset.card_bij (fun v hv =>
            ⟨v.1, (Finset.mem_filter.mp hv).2 ▸ v.2.2⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · rintro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
          have hj1 : j1 = j := (Finset.mem_filter.mp h1).2
          have hj2 : j2 = j := (Finset.mem_filter.mp h2).2
          subst hj1; subst hj2
          dsimp only at heq
          cases heq; rfl
        · rintro ⟨i, k⟩ _
          exact ⟨⟨i, j, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hbi, Finset.card_sigma]
      simp
    have hUj_eq : Uj.card = Vj.card := by
      refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u1 _ u2 _ heq; exact hf_inj heq
      · intro v hv
        obtain ⟨u, rfl⟩ := hf_bij.2 v
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    let UjL : Finset U := Uj.filter (fun u => match u with | Sum.inl _ => True | Sum.inr _ => False)
    let UjR : Finset U := Uj.filter (fun u => match u with | Sum.inl _ => False | Sum.inr _ => True)
    have hUj_union : Uj = UjL ∪ UjR := by
      ext u; cases u <;> simp [UjL, UjR]
    have hUj_disj : Disjoint UjL UjR := by
      refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
      cases u <;> simp [UjL, UjR] at h1 h2
    have hUjL_card : UjL.card = ∑ i : Fin m, X i j := by
      have hbi : UjL.card = ((Finset.univ : Finset (Fin m)).sigma
          (fun i => Finset.univ.filter (fun x : Fin (a i) => (f (Sum.inl ⟨i, x⟩)).2.1 = j))).card := by
        refine Finset.card_bij (fun u hu =>
            match u, hu with
            | Sum.inl p, _ => p
            | Sum.inr _, hu => by simp [UjL] at hu) ?_ ?_ ?_
        · intro u hu; cases u with
          | inl p =>
            have hfj : (f (Sum.inl p)).2.1 = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩⟩
          | inr _ => simp [UjL] at hu
        · intro u1 h1 u2 h2 heq; cases u1 <;> cases u2
          · exact congrArg Sum.inl heq
          · simp [UjL] at h2
          · simp [UjL] at h1
          · simp [UjL] at h1
        · rintro ⟨i, x⟩ hp
          have hfj : (f (Sum.inl ⟨i, x⟩)).2.1 = j := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          exact ⟨Sum.inl ⟨i, x⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩, trivial⟩, rfl⟩
      rw [hbi, Finset.card_sigma]
    have hUjR_card : UjR.card = s j := by
      have hbi : UjR.card = (Finset.univ : Finset (Fin (s j))).card := by
        refine Finset.card_bij (fun u hu =>
            match u, hu with
            | Sum.inr ⟨j', y⟩, hu =>
              have hjj : j' = j := by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
                have h2 := hf_col j' y
                exact h2.symm.trans h1
              hjj ▸ y
            | Sum.inl _, hu => by simp [UjR] at hu) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro u1 h1 u2 h2 heq
          cases u1 with
          | inl _ => simp [UjR] at h1
          | inr q1 =>
            cases u2 with
            | inl _ => simp [UjR] at h2
            | inr q2 =>
              have hj1 : q1.1 = j := (hf_col q1.1 q1.2).symm.trans (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
              have hj2 : q2.1 = j := (hf_col q2.1 q2.2).symm.trans (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
              rcases q1 with ⟨j1, y1⟩; rcases q2 with ⟨j2, y2⟩
              dsimp only at hj1 hj2 heq; subst hj1; subst hj2
              subst heq; rfl
        · intro y _
          refine ⟨Sum.inr ⟨j, y⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_col j y⟩, trivial⟩
      rw [hbi, Finset.card_univ, Fintype.card_fin]
    have hle := hcol_le j
    rw [hUj_union, Finset.card_union_of_disjoint hUj_disj, hUjL_card, hUjR_card, hVj_card] at hUj_eq
    simp only [s] at hUj_eq
    omega

/- ### 3. General s-step wide interval-matrix realization (all s >= 1) -/

private theorem fin_interval_partition {k m : ℕ} (u : Fin k → ℕ) (hsum : ∑ i : Fin k, u i = m) :
    ∀ p : Fin m, ∃! i : Fin k,
      (∑ a ∈ Finset.univ.filter (· < i), u a) ≤ p.val ∧
      p.val < (∑ a ∈ Finset.univ.filter (· < i), u a) + u i := by
  classical
  let off : Fin k → ℕ := fun i => ∑ a ∈ Finset.univ.filter (· < i), u a
  have hmono : ∀ i j : Fin k, i < j → off i + u i ≤ off j := by
    intro i j hij
    have hsub : Finset.univ.filter (· < i) ∪ {i} ⊆ Finset.univ.filter (· < j) := by
      intro a ha
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ha ⊢
      rcases ha with h | rfl
      · exact lt_trans h hij
      · exact hij
    have hdisj : Disjoint (Finset.univ.filter (· < i)) {i} := by
      simp [Finset.disjoint_singleton_right]
    calc
      off i + u i = ∑ a ∈ Finset.univ.filter (· < i) ∪ {i}, u a := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
      _ ≤ off j := Finset.sum_le_sum_of_subset hsub
  have hex : ∀ p : Fin m, ∃ i : Fin k, off i ≤ p.val ∧ p.val < off i + u i := by
    intro p
    have hne : (Finset.univ.filter (fun i : Fin k => p.val < off i + u i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hge : ∀ i : Fin k, off i + u i ≤ p.val := by
        intro i
        have hnot : i ∉ Finset.univ.filter (fun i : Fin k => p.val < off i + u i) := by
          rw [hempty]; exact Finset.notMem_empty i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        simp at hsum
        have := p.isLt; omega
      let last : Fin k := ⟨k - 1, by omega⟩
      have hlast_sum : off last + u last = m := by
        have hunion : Finset.univ.filter (· < last) ∪ {last} = Finset.univ := by
          ext a
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
          by_cases h : a = last
          · exact Or.inr h
          · exact Or.inl (lt_of_le_of_ne (by show a.val ≤ k - 1; omega) h)
        have hdisj : Disjoint (Finset.univ.filter (· < last)) {last} := by
          simp [Finset.disjoint_singleton_right]
        rw [← hsum, ← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      have := hge last
      have := p.isLt
      omega
    let S := Finset.univ.filter (fun i : Fin k => p.val < off i + u i)
    let i₀ : Fin k := S.min' hne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hne
    have hi₀_lt : p.val < off i₀ + u i₀ := (Finset.mem_filter.mp hi₀_mem).2
    refine ⟨i₀, ?_, hi₀_lt⟩
    by_cases hzero : i₀.val = 0
    · have hempty : Finset.univ.filter (· < i₀) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hlt; have : a.val < i₀.val := hlt; omega
      simp [off, hempty]
    · let prev : Fin k := ⟨i₀.val - 1, by omega⟩
      have hprev_lt : prev < i₀ := by show i₀.val - 1 < i₀.val; omega
      have hprev_not : prev ∉ S := fun hp => not_lt_of_ge (Finset.min'_le S prev hp) hprev_lt
      have hprev_le : off prev + u prev ≤ p.val := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hprev_not
        exact hprev_not
      have hoff_eq : off i₀ = off prev + u prev := by
        have hunion : Finset.univ.filter (· < prev) ∪ {prev} = Finset.univ.filter (· < i₀) := by
          ext a
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro (h | rfl)
            · exact lt_trans h hprev_lt
            · exact hprev_lt
          · intro hlt
            by_cases heq : a = prev
            · exact Or.inr heq
            · left; show a.val < prev.val
              have h1 : a.val < i₀.val := hlt
              have h2 : a.val ≠ i₀.val - 1 := fun h => heq (Fin.ext h)
              dsimp only [prev]; omega
        have hdisj : Disjoint (Finset.univ.filter (· < prev)) {prev} := by
          simp [Finset.disjoint_singleton_right]
        show ∑ a ∈ Finset.univ.filter (· < i₀), u a = off prev + u prev
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      omega
  intro p
  obtain ⟨i, hi1, hi2⟩ := hex p
  refine ⟨i, ⟨hi1, hi2⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := hmono j i hlt; dsimp only [off] at hm hi1 hi2; omega
  · have hm := hmono i j hgt; dsimp only [off] at hm hi1 hi2; omega

private theorem exists_matrix_slice {k l m d : ℕ}
    (u : Fin k → ℕ) (v : Fin l → ℕ)
    (hsumu : ∑ i : Fin k, u i = m) (hsumv : ∑ j : Fin l, v j = m)
    (M : Fin k → Fin l → ℕ)
    (hrow : ∀ i, ∑ j : Fin l, M i j = u i * d)
    (hcol : ∀ j, ∑ i : Fin k, M i j = v j * d) :
    ∃ a : Fin d → Fin k → Fin l → ℕ,
      (∀ t i, ∑ j : Fin l, a t i j = u i) ∧
      (∀ t j, ∑ i : Fin k, a t i j = v j) ∧
      (∀ i j, ∑ t : Fin d, a t i j = M i j) := by
  classical
  let offU : Fin k → ℕ := fun i => ∑ a ∈ Finset.univ.filter (· < i), u a
  let offV : Fin l → ℕ := fun j => ∑ b ∈ Finset.univ.filter (· < j), v b
  let blockU : Fin m → Fin k := fun p => (fin_interval_partition u hsumu p).exists.choose
  have hblockU : ∀ p : Fin m, offU (blockU p) ≤ p.val ∧ p.val < offU (blockU p) + u (blockU p) :=
    fun p => (fin_interval_partition u hsumu p).exists.choose_spec
  have hblockU_eq : ∀ (p : Fin m) (i : Fin k),
      blockU p = i ↔ offU i ≤ p.val ∧ p.val < offU i + u i := by
    intro p i
    constructor
    · rintro rfl; exact hblockU p
    · intro hi; exact (fin_interval_partition u hsumu p).unique (hblockU p) hi
  let blockV : Fin m → Fin l := fun q => (fin_interval_partition v hsumv q).exists.choose
  have hblockV : ∀ q : Fin m, offV (blockV q) ≤ q.val ∧ q.val < offV (blockV q) + v (blockV q) :=
    fun q => (fin_interval_partition v hsumv q).exists.choose_spec
  have hblockV_eq : ∀ (q : Fin m) (j : Fin l),
      blockV q = j ↔ offV j ≤ q.val ∧ q.val < offV j + v j := by
    intro q j
    constructor
    · rintro rfl; exact hblockV q
    · intro hj; exact (fin_interval_partition v hsumv q).unique (hblockV q) hj
  have hcard_blockU : ∀ i : Fin k, (Finset.univ.filter (fun p : Fin m => blockU p = i)).card = u i := by
    intro i
    have hoff_le : offU i + u i ≤ m := by
      have hsub : Finset.univ.filter (· < i) ∪ {i} ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint (Finset.univ.filter (· < i)) {i} := by simp [Finset.disjoint_singleton_right]
      calc offU i + u i = ∑ a ∈ Finset.univ.filter (· < i) ∪ {i}, u a := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ a : Fin k, u a := Finset.sum_le_sum_of_subset hsub
        _ = m := hsumu
    have hbi : (Finset.univ.filter (fun p : Fin m => blockU p = i)).card = (Finset.range (u i)).card := by
      refine Finset.card_bij (fun p _ => p.val - offU i) ?_ ?_ ?_
      · intro p hp
        have h := (hblockU_eq p i).mp (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      · intro p1 h1 p2 h2 heq
        have hp1 := (hblockU_eq p1 i).mp (Finset.mem_filter.mp h1).2
        have hp2 := (hblockU_eq p2 i).mp (Finset.mem_filter.mp h2).2
        exact Fin.ext (by omega)
      · intro r hr
        have hlt : r < u i := Finset.mem_range.mp hr
        refine ⟨⟨offU i + r, by omega⟩, ?_, by dsimp only; omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockU_eq ⟨offU i + r, by omega⟩ i).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    rw [hbi, Finset.card_range]
  have hcard_blockV : ∀ j : Fin l, (Finset.univ.filter (fun q : Fin m => blockV q = j)).card = v j := by
    intro j
    have hoff_le : offV j + v j ≤ m := by
      have hsub : Finset.univ.filter (· < j) ∪ {j} ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint (Finset.univ.filter (· < j)) {j} := by simp [Finset.disjoint_singleton_right]
      calc offV j + v j = ∑ b ∈ Finset.univ.filter (· < j) ∪ {j}, v b := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ b : Fin l, v b := Finset.sum_le_sum_of_subset hsub
        _ = m := hsumv
    have hbi : (Finset.univ.filter (fun q : Fin m => blockV q = j)).card = (Finset.range (v j)).card := by
      refine Finset.card_bij (fun q _ => q.val - offV j) ?_ ?_ ?_
      · intro q hq
        have h := (hblockV_eq q j).mp (Finset.mem_filter.mp hq).2
        exact Finset.mem_range.mpr (by omega)
      · intro q1 h1 q2 h2 heq
        have hq1 := (hblockV_eq q1 j).mp (Finset.mem_filter.mp h1).2
        have hq2 := (hblockV_eq q2 j).mp (Finset.mem_filter.mp h2).2
        exact Fin.ext (by omega)
      · intro r hr
        have hlt : r < v j := Finset.mem_range.mp hr
        refine ⟨⟨offV j + r, by omega⟩, ?_, by dsimp only; omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockV_eq ⟨offV j + r, by omega⟩ j).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    rw [hbi, Finset.card_range]
  -- Step 1: expand each row block i into u i rows -> Rmat : Fin m → Fin l → ℕ
  have hR_each : ∀ i : Fin k, ∃ W : ℕ → ℕ → ℕ,
      (∀ j : Fin l, ∑ r ∈ Finset.range (u i), W j.val r = M i j) ∧
      (∀ r, r < u i → ∑ j : Fin l, W j.val r = d) := by
    intro i
    by_cases hui : u i = 0
    · refine ⟨fun _ _ => 0, ?_, fun r hr => by omega⟩
      intro j
      have h0 : M i j = 0 := by
        have hs := hrow i; rw [hui, zero_mul] at hs
        exact (Finset.sum_eq_zero_iff.mp hs) j (Finset.mem_univ j)
      simp [hui, h0]
    · let g : ℕ → ℕ := fun j => if hj : j < l then M i ⟨j, hj⟩ else 0
      have hg : ∑ j ∈ Finset.range l, g j = u i * d := by
        rw [← Fin.sum_univ_eq_sum_range]; simpa [g] using hrow i
      obtain ⟨W, _, hW_row, hW_col⟩ := exists_cyclic_weight (u i) l d (by omega) g hg
      refine ⟨W, fun j => ?_, fun r hr => ?_⟩
      · simpa [g, j.isLt] using hW_row j.val
      · rw [Fin.sum_univ_eq_sum_range (fun j => W j r) l]
        exact hW_col r hr
  choose Wrow hWrow_sum hWrow_d using hR_each
  let Rmat : Fin m → Fin l → ℕ := fun p j => Wrow (blockU p) j.val (p.val - offU (blockU p))
  have hRmat_row : ∀ p : Fin m, ∑ j : Fin l, Rmat p j = d := by
    intro p
    have hp := hblockU p
    exact hWrow_d (blockU p) (p.val - offU (blockU p)) (by omega)
  have hRmat_block : ∀ (i : Fin k) (j : Fin l),
      ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i), Rmat p j = M i j := by
    intro i j
    have hoff_le : offU i + u i ≤ m := by
      have hsub : Finset.univ.filter (· < i) ∪ {i} ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint (Finset.univ.filter (· < i)) {i} := by simp [Finset.disjoint_singleton_right]
      calc offU i + u i = ∑ a ∈ Finset.univ.filter (· < i) ∪ {i}, u a := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ a : Fin k, u a := Finset.sum_le_sum_of_subset hsub
        _ = m := hsumu
    rw [← hWrow_sum i j]
    refine Finset.sum_nbij (fun p : Fin m => p.val - offU i) ?_ ?_ ?_ ?_
    · intro p hp
      have h := (hblockU_eq p i).mp (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    · intro p1 h1 p2 h2 heq
      have hp1 := (hblockU_eq p1 i).mp (Finset.mem_filter.mp h1).2
      have hp2 := (hblockU_eq p2 i).mp (Finset.mem_filter.mp h2).2
      dsimp only at heq; exact Fin.ext (by omega)
    · intro r hr
      have hlt : r < u i := Finset.mem_range.mp hr
      refine ⟨⟨offU i + r, by omega⟩, ?_, by dsimp only; omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockU_eq ⟨offU i + r, by omega⟩ i).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · intro p hp
      have hbi : blockU p = i := (Finset.mem_filter.mp hp).2
      simp [Rmat, hbi]
  have hRmat_col : ∀ j : Fin l, ∑ p : Fin m, Rmat p j = v j * d := by
    intro j
    rw [← Finset.sum_fiberwise_of_maps_to (g := blockU) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hcongr : ∑ i : Fin k, ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i), Rmat p j =
        ∑ i : Fin k, M i j := Finset.sum_congr rfl fun i _ => hRmat_block i j
    rw [hcongr, hcol j]
  -- Step 2: expand each col block j into v j columns -> Qmat : Fin m → Fin m → ℕ
  have hQ_each : ∀ j : Fin l, ∃ W : ℕ → ℕ → ℕ,
      (∀ p : Fin m, ∑ r ∈ Finset.range (v j), W p.val r = Rmat p j) ∧
      (∀ r, r < v j → ∑ p : Fin m, W p.val r = d) := by
    intro j
    by_cases hvj : v j = 0
    · refine ⟨fun _ _ => 0, ?_, fun r hr => by omega⟩
      intro p
      have h0 : Rmat p j = 0 := by
        have hs := hRmat_col j; rw [hvj, zero_mul] at hs
        exact (Finset.sum_eq_zero_iff.mp hs) p (Finset.mem_univ p)
      simp [hvj, h0]
    · let g : ℕ → ℕ := fun p => if hp : p < m then Rmat ⟨p, hp⟩ j else 0
      have hg : ∑ p ∈ Finset.range m, g p = v j * d := by
        rw [← Fin.sum_univ_eq_sum_range]; simpa [g] using hRmat_col j
      obtain ⟨W, _, hW_row, hW_col⟩ := exists_cyclic_weight (v j) m d (by omega) g hg
      refine ⟨W, fun p => ?_, fun r hr => ?_⟩
      · simpa [g, p.isLt] using hW_row p.val
      · rw [Fin.sum_univ_eq_sum_range (fun p => W p r) m]
        exact hW_col r hr
  choose Wcol hWcol_sum hWcol_d using hQ_each
  let Qmat : Fin m → Fin m → ℕ := fun p q => Wcol (blockV q) p.val (q.val - offV (blockV q))
  have hQmat_block : ∀ (p : Fin m) (j : Fin l),
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => blockV q = j), Qmat p q = Rmat p j := by
    intro p j
    have hoff_le : offV j + v j ≤ m := by
      have hsub : Finset.univ.filter (· < j) ∪ {j} ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint (Finset.univ.filter (· < j)) {j} := by simp [Finset.disjoint_singleton_right]
      calc offV j + v j = ∑ b ∈ Finset.univ.filter (· < j) ∪ {j}, v b := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ b : Fin l, v b := Finset.sum_le_sum_of_subset hsub
        _ = m := hsumv
    rw [← hWcol_sum j p]
    refine Finset.sum_nbij (fun q : Fin m => q.val - offV j) ?_ ?_ ?_ ?_
    · intro q hq
      have h := (hblockV_eq q j).mp (Finset.mem_filter.mp hq).2
      exact Finset.mem_range.mpr (by omega)
    · intro q1 h1 q2 h2 heq
      have hq1 := (hblockV_eq q1 j).mp (Finset.mem_filter.mp h1).2
      have hq2 := (hblockV_eq q2 j).mp (Finset.mem_filter.mp h2).2
      dsimp only at heq; exact Fin.ext (by omega)
    · intro r hr
      have hlt : r < v j := Finset.mem_range.mp hr
      refine ⟨⟨offV j + r, by omega⟩, ?_, by dsimp only; omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblockV_eq ⟨offV j + r, by omega⟩ j).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · intro q hq
      have hbj : blockV q = j := (Finset.mem_filter.mp hq).2
      simp [Qmat, hbj]
  have hQmat_row : ∀ p : Fin m, ∑ q : Fin m, Qmat p q = d := by
    intro p
    rw [← Finset.sum_fiberwise_of_maps_to (g := blockV) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hcongr : ∑ j : Fin l, ∑ q ∈ Finset.univ.filter (fun q : Fin m => blockV q = j), Qmat p q =
        ∑ j : Fin l, Rmat p j := Finset.sum_congr rfl fun j _ => hQmat_block p j
    rw [hcongr, hRmat_row p]
  have hQmat_col : ∀ q : Fin m, ∑ p : Fin m, Qmat p q = d := by
    intro q
    have hq := hblockV q
    exact hWcol_d (blockV q) (q.val - offV (blockV q)) (by omega)
  -- Step 3: decompose d-regular m x m matrix Qmat into d permutations
  obtain ⟨σ, hσ⟩ := exists_regular_matrix_decomp Qmat hQmat_row hQmat_col
  let a : Fin d → Fin k → Fin l → ℕ := fun t i j =>
    (Finset.univ.filter (fun p : Fin m => blockU p = i ∧ blockV (σ t p) = j)).card
  refine ⟨a, ?_, ?_, ?_⟩
  · intro t i
    have hfib : (Finset.univ.filter (fun p : Fin m => blockU p = i)).card =
        ∑ j : Fin l, a t i j := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p => blockV (σ t p)) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; ext p; simp [Finset.mem_filter]
    rw [← hfib, hcard_blockU i]
  · intro t j
    have hfib : (Finset.univ.filter (fun p : Fin m => blockV (σ t p) = j)).card =
        ∑ i : Fin k, a t i j := by
      rw [Finset.card_eq_sum_card_fiberwise (f := blockU) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ext p; simp [Finset.mem_filter, and_comm]
    rw [← hfib]
    have hbi : (Finset.univ.filter (fun p : Fin m => blockV (σ t p) = j)).card =
        (Finset.univ.filter (fun q : Fin m => blockV q = j)).card := by
      refine Finset.card_bij (fun p _ => σ t p) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ heq; exact (σ t).injective heq
      · intro q hq
        exact ⟨(σ t).symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩,
          (σ t).apply_symm_apply q⟩
    rw [hbi, hcard_blockV j]
  · intro i j
    have hstep1 : ∑ t : Fin d, a t i j =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i),
          ∑ q ∈ Finset.univ.filter (fun q : Fin m => blockV q = j), Qmat p q := by
      calc
        ∑ t : Fin d, a t i j
            = ∑ t : Fin d, ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i),
                if blockV (σ t p) = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [a, Finset.card_filter]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hpi : blockU p = i <;> simp [hpi]
        _ = ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i),
              ∑ t : Fin d, if blockV (σ t p) = j then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i),
              ∑ q ∈ Finset.univ.filter (fun q : Fin m => blockV q = j), Qmat p q := by
              refine Finset.sum_congr rfl fun p _ => ?_
              have hsplit : ∑ t : Fin d, (if blockV (σ t p) = j then (1 : ℕ) else 0) =
                  ∑ t : Fin d, ∑ q ∈ Finset.univ.filter (fun q : Fin m => blockV q = j),
                    if σ t p = q then 1 else 0 := by
                refine Finset.sum_congr rfl fun t _ => ?_
                by_cases hq : blockV (σ t p) = j
                · rw [if_pos hq]
                  symm
                  rw [Finset.sum_eq_single (σ t p)]
                  · simp
                  · intro q _ hne; exact if_neg (Ne.symm hne)
                  · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
                · rw [if_neg hq]
                  symm
                  refine Finset.sum_eq_zero fun q hqm => ?_
                  have hqj : blockV q = j := (Finset.mem_filter.mp hqm).2
                  exact if_neg (fun heq : σ t p = q => hq (heq.symm ▸ hqj))
              rw [hsplit, Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← Finset.card_filter, hσ p q]
    rw [hstep1]
    have hstep2 : ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i),
        ∑ q ∈ Finset.univ.filter (fun q : Fin m => blockV q = j), Qmat p q =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m => blockU p = i), Rmat p j :=
      Finset.sum_congr rfl fun p _ => hQmat_block p j
    rw [hstep2, hRmat_block i j]

theorem cdsColorable_of_wide_interval_matrix (μ : YoungDiagram) {s : ℕ}
    (r w : Fin s → ℕ)
    (hRm : ∑ i : Fin s, r i ≤ ∑ j : Fin s, w j)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      ∃ i j : Fin s, i ≤ j ∧
        (∑ a ∈ Finset.univ.filter (· < i), r a) ≤ p.1 ∧
        p.1 < (∑ a ∈ Finset.univ.filter (· < i), r a) + r i ∧
        (∑ b ∈ Finset.univ.filter (j < ·), w b) ≤ p.2 ∧
        p.2 < (∑ b ∈ Finset.univ.filter (j < ·), w b) + w j)
    (X : Fin s → Fin s → Fin s → ℕ)
    (hX0 : ∀ i j ℓ, (j < i ∨ ℓ < i) → X i j ℓ = 0)
    (hXrow : ∀ i ℓ, i ≤ ℓ → ∑ j : Fin s, X i j ℓ = r i * w ℓ)
    (hXcol : ∀ i j, i ≤ j → ∑ ℓ : Fin s, X i j ℓ = r i * w j)
    (hXcap : ∀ j ℓ, ∑ i : Fin s, X i j ℓ ≤ w j * w ℓ) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let R : ℕ := ∑ i : Fin s, r i
  let m : ℕ := ∑ j : Fin s, w j
  let rowOff : Fin s → ℕ := fun i => ∑ a ∈ Finset.univ.filter (· < i), r a
  let colOff : Fin s → ℕ := fun j => ∑ b ∈ Finset.univ.filter (j < ·), w b
  let cLen : Fin s → ℕ := fun i => ∑ b ∈ Finset.univ.filter (i ≤ ·), w b
  let colH : Fin s → ℕ := fun j => ∑ a ∈ Finset.univ.filter (· ≤ j), r a
  have hcLen_eq : ∀ i : Fin s, cLen i = colOff i + w i := by
    intro i
    have hunion : Finset.univ.filter (i ≤ ·) = Finset.univ.filter (i < ·) ∪ {i} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) {i} := by simp [Finset.disjoint_singleton_right]
    show ∑ b ∈ Finset.univ.filter (i ≤ ·), w b = colOff i + w i
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hcolH_eq : ∀ j : Fin s, colH j = rowOff j + r j := by
    intro j
    have hunion : Finset.univ.filter (· ≤ j) = Finset.univ.filter (· < j) ∪ {j} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
      exact le_iff_lt_or_eq
    have hdisj : Disjoint (Finset.univ.filter (· < j)) {j} := by simp [Finset.disjoint_singleton_right]
    show ∑ a ∈ Finset.univ.filter (· ≤ j), r a = rowOff j + r j
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hcLen_le_m : ∀ i : Fin s, cLen i ≤ m := fun i =>
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hcolH_le_R : ∀ j : Fin s, colH j ≤ R := fun j =>
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Reverse-order column/color interval partition
  let wRev : Fin s → ℕ := fun k => w k.rev
  have hsum_wRev : ∑ k : Fin s, wRev k = m :=
    Equiv.sum_comp Fin.revPerm w
  have hoff_wRev : ∀ j : Fin s, ∑ a ∈ Finset.univ.filter (· < j.rev), wRev a = colOff j := by
    intro j
    refine Finset.sum_nbij Fin.rev ?_ ?_ ?_ ?_
    · intro a ha
      have hlt : a < j.rev := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using Fin.rev_lt_rev.mpr hlt
    · intro a1 _ a2 _ h; exact Fin.rev_injective h
    · intro b hb
      have hlt : j < b := (Finset.mem_filter.mp hb).2
      refine ⟨b.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev b⟩
      exact Fin.rev_lt_rev.mpr hlt
    · intro _ _; rfl
  let stripOf : Fin m → Fin s := fun t => ((fin_interval_partition wRev hsum_wRev t).exists.choose).rev
  have hstrip : ∀ t : Fin m, colOff (stripOf t) ≤ t.val ∧ t.val < colOff (stripOf t) + w (stripOf t) := by
    intro t
    have h := (fin_interval_partition wRev hsum_wRev t).exists.choose_spec
    have hrev := hoff_wRev (stripOf t)
    simp only [stripOf, Fin.rev_rev] at hrev ⊢
    rw [← hrev]; exact h
  have hstrip_eq : ∀ (t : Fin m) (j : Fin s),
      stripOf t = j ↔ colOff j ≤ t.val ∧ t.val < colOff j + w j := by
    intro t j
    constructor
    · rintro rfl; exact hstrip t
    · intro hj
      have h1 := (fin_interval_partition wRev hsum_wRev t).exists.choose_spec
      have h2 : (∑ a ∈ Finset.univ.filter (· < j.rev), wRev a) ≤ t.val ∧
          t.val < (∑ a ∈ Finset.univ.filter (· < j.rev), wRev a) + wRev j.rev := by
        rw [hoff_wRev j]; simpa [wRev] using hj
      have hu := (fin_interval_partition wRev hsum_wRev t).unique h1 h2
      dsimp only [stripOf]; rw [hu, Fin.rev_rev]
  have hlt_cLen_iff : ∀ (t : Fin m) (i : Fin s), t.val < cLen i ↔ i ≤ stripOf t := by
    intro t i
    have hst := hstrip t
    have hmono : ∀ a b : Fin s, a ≤ b → cLen b ≤ cLen a := fun a b hab =>
      Finset.sum_le_sum_of_subset fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hab (Finset.mem_filter.mp hx).2⟩
    have hstep_le : ∀ a b : Fin s, b < a → cLen a ≤ colOff b := fun a b hba =>
      Finset.sum_le_sum_of_subset fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hba (Finset.mem_filter.mp hx).2⟩
    constructor
    · intro hlt
      by_contra hnot
      have hlt' : stripOf t < i := lt_of_not_ge hnot
      have := hstep_le i (stripOf t) hlt'
      omega
    · intro hle
      have := hmono i (stripOf t) hle
      rw [hcLen_eq (stripOf t)] at this
      omega
  -- Row interval partition
  let rowOf : Fin R → Fin s := fun u => (fin_interval_partition r rfl u).exists.choose
  have hrowOf : ∀ u : Fin R, rowOff (rowOf u) ≤ u.val ∧ u.val < rowOff (rowOf u) + r (rowOf u) :=
    fun u => (fin_interval_partition r rfl u).exists.choose_spec
  have hrowOf_eq : ∀ (u : Fin R) (i : Fin s),
      rowOf u = i ↔ rowOff i ≤ u.val ∧ u.val < rowOff i + r i := by
    intro u i
    constructor
    · rintro rfl; exact hrowOf u
    · intro hi; exact (fin_interval_partition r rfl u).unique (hrowOf u) hi
  have hlt_colH_iff : ∀ (u : Fin R) (j : Fin s), u.val < colH j ↔ rowOf u ≤ j := by
    intro u j
    have hru := hrowOf u
    have hmono : ∀ a b : Fin s, a ≤ b → colH a ≤ colH b := fun a b hab =>
      Finset.sum_le_sum_of_subset fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 hab⟩
    have hstep_le : ∀ a b : Fin s, b < a → colH b ≤ rowOff a := fun a b hba =>
      Finset.sum_le_sum_of_subset fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hx).2 hba⟩
    constructor
    · intro hlt
      by_contra hnot
      have := hstep_le (rowOf u) j (lt_of_not_ge hnot)
      omega
    · intro hle
      have := hmono (rowOf u) j hle
      rw [hcolH_eq (rowOf u)] at this
      omega
  -- Characterize μ.colLen t for all t : ℕ
  have hcolLen_eq : ∀ t : ℕ, μ.colLen t =
      if ht : t < m then colH (stripOf ⟨t, ht⟩) else 0 := by
    intro t
    split_ifs with ht
    · let ℓ : Fin s := stripOf ⟨t, ht⟩
      have hℓ := hstrip ⟨t, ht⟩
      apply le_antisymm
      · by_contra hgt
        have hmem : (colH ℓ, t) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp only [ℓ] at hgt ⊢; omega)
        obtain ⟨i, j, hij, hi1, hi2, hj1, hj2⟩ := (hμ (colH ℓ, t)).mp hmem
        have hj_eq : j = ℓ := ((hstrip_eq ⟨t, ht⟩ j).mpr ⟨hj1, hj2⟩).symm
        subst hj_eq
        have hiR : colH ℓ < R := by
          have h1 : rowOff i + r i ≤ R := by rw [← hcolH_eq i]; exact hcolH_le_R i
          dsimp only [rowOff] at h1; omega
        have hi_eq : rowOf ⟨colH ℓ, hiR⟩ = i :=
          (hrowOf_eq ⟨colH ℓ, hiR⟩ i).mpr ⟨hi1, hi2⟩
        have hlt_colH := (hlt_colH_iff ⟨colH ℓ, hiR⟩ ℓ).mpr (by rw [hi_eq]; exact hij)
        dsimp only at hlt_colH; omega
      · by_contra hlt
        have hlt' : μ.colLen t < colH ℓ := by dsimp only [ℓ] at hlt ⊢; omega
        have hR : μ.colLen t < R := lt_of_lt_of_le hlt' (hcolH_le_R ℓ)
        let i : Fin s := rowOf ⟨μ.colLen t, hR⟩
        have hi_le : i ≤ ℓ := (hlt_colH_iff ⟨μ.colLen t, hR⟩ ℓ).mp hlt'
        have hri := hrowOf ⟨μ.colLen t, hR⟩
        have hmem : (μ.colLen t, t) ∈ μ :=
          (hμ (μ.colLen t, t)).mpr ⟨i, ℓ, hi_le, hri.1, hri.2, hℓ.1, hℓ.2⟩
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
    · by_contra hne
      have hmem : (0, t) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      obtain ⟨_, j, _, _, _, _, hj2⟩ := (hμ (0, t)).mp hmem
      have hjm : colOff j + w j ≤ m := by rw [← hcLen_eq j]; exact hcLen_le_m j
      dsimp only [colOff] at hjm; omega
  -- Step 1: Split each interval ℓ across its w ℓ colors via exists_matrix_slice
  have hStep1 : ∀ ℓ : Fin s, ∃ a : Fin (w ℓ) → Fin s → Fin s → ℕ,
      (∀ t i, ∑ j : Fin s, a t i j = if i ≤ ℓ then r i else 0) ∧
      (∀ t j, ∑ i : Fin s, a t i j ≤ w j) ∧
      (∀ i j, ∑ t : Fin (w ℓ), a t i j = X i j ℓ) := by
    intro ℓ
    let uℓ : Fin (s + 1) → ℕ :=
      Fin.snoc (fun i : Fin s => if i ≤ ℓ then r i else 0) (m - colH ℓ)
    have hsum_uℓ : ∑ p : Fin (s + 1), uℓ p = m := by
      rw [Fin.sum_univ_castSucc]
      simp only [uℓ, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← Finset.sum_filter]
      have hle : colH ℓ ≤ m := le_trans (hcolH_le_R ℓ) hRm
      show colH ℓ + (m - colH ℓ) = m
      omega
    let Mℓ : Fin (s + 1) → Fin s → ℕ :=
      Fin.snoc (fun i j => X i j ℓ) (fun j => w j * w ℓ - ∑ i : Fin s, X i j ℓ)
    have hMℓ_row : ∀ p : Fin (s + 1), ∑ j : Fin s, Mℓ p j = uℓ p * w ℓ := by
      refine Fin.lastCases ?_ ?_
      · simp only [Mℓ, uℓ, Fin.snoc_last]
        have hadd : (∑ j : Fin s, (w j * w ℓ - ∑ i : Fin s, X i j ℓ)) +
            ∑ j : Fin s, ∑ i : Fin s, X i j ℓ = ∑ j : Fin s, w j * w ℓ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := hXcap j ℓ; omega
        have hXtot : ∑ j : Fin s, ∑ i : Fin s, X i j ℓ = colH ℓ * w ℓ := by
          rw [Finset.sum_comm]
          calc ∑ i : Fin s, ∑ j : Fin s, X i j ℓ
              = ∑ i : Fin s, if i ≤ ℓ then r i * w ℓ else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                split_ifs with hi
                · exact hXrow i ℓ hi
                · exact Finset.sum_eq_zero fun j _ => hX0 i j ℓ (Or.inr (lt_of_not_ge hi))
            _ = ∑ i ∈ Finset.univ.filter (· ≤ ℓ), r i * w ℓ := by rw [Finset.sum_filter]
            _ = colH ℓ * w ℓ := by rw [← Finset.sum_mul]
        have hwm : ∑ j : Fin s, w j * w ℓ = m * w ℓ := by rw [← Finset.sum_mul]
        have hsub : (m - colH ℓ) * w ℓ = m * w ℓ - colH ℓ * w ℓ := Nat.sub_mul m (colH ℓ) (w ℓ)
        omega
      · intro i
        simp only [Mℓ, uℓ, Fin.snoc_castSucc]
        split_ifs with hi
        · exact hXrow i ℓ hi
        · simp only [zero_mul]
          exact Finset.sum_eq_zero fun j _ => hX0 i j ℓ (Or.inr (lt_of_not_ge hi))
    have hMℓ_col : ∀ j : Fin s, ∑ p : Fin (s + 1), Mℓ p j = w j * w ℓ := by
      intro j
      rw [Fin.sum_univ_castSucc]
      simp only [Mℓ, Fin.snoc_castSucc, Fin.snoc_last]
      have := hXcap j ℓ; omega
    obtain ⟨a, harow, hacol, hasum⟩ := exists_matrix_slice uℓ w hsum_uℓ rfl Mℓ hMℓ_row hMℓ_col
    refine ⟨fun t i j => a t i.castSucc j, ?_, ?_, ?_⟩
    · intro t i
      simpa [uℓ, Fin.snoc_castSucc] using harow t i.castSucc
    · intro t j
      have htot := hacol t j
      rw [Fin.sum_univ_castSucc] at htot
      dsimp only at htot ⊢
      omega
    · intro i j
      simpa [Mℓ, Fin.snoc_castSucc] using hasum i.castSucc j
  choose aSlice ha_row ha_col ha_sum using hStep1
  let A : Fin m → Fin s → Fin s → ℕ := fun t i j =>
    aSlice (stripOf t) ⟨t.val - colOff (stripOf t), by have := hstrip t; omega⟩ i j
  have hA_zero : ∀ (t : Fin m) (i j : Fin s), (j < i ∨ stripOf t < i) → A t i j = 0 := by
    intro t i j hbad
    have hle : A t i j ≤ ∑ u : Fin (w (stripOf t)), aSlice (stripOf t) u i j := by
      dsimp only [A]
      exact Finset.single_le_sum (f := fun u : Fin (w (stripOf t)) => aSlice (stripOf t) u i j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    rw [ha_sum (stripOf t) i j, hX0 i j (stripOf t) hbad] at hle
    omega
  have hA_row : ∀ (t : Fin m) (i : Fin s), i ≤ stripOf t → ∑ j : Fin s, A t i j = r i := by
    intro t i hi
    simpa [A, hi] using ha_row (stripOf t) ⟨t.val - colOff (stripOf t), by have := hstrip t; omega⟩ i
  have hA_col : ∀ (t : Fin m) (j : Fin s), ∑ i : Fin s, A t i j ≤ w j := fun t j =>
    ha_col (stripOf t) ⟨t.val - colOff (stripOf t), by have := hstrip t; omega⟩ j
  have hA_sum : ∀ (i j : Fin s), i ≤ j → ∑ t : Fin m, A t i j = r i * w j := by
    intro i j hij
    rw [← Finset.sum_fiberwise_of_maps_to (g := stripOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ ℓ : Fin s, ∑ t ∈ Finset.univ.filter (fun t : Fin m => stripOf t = ℓ), A t i j = X i j ℓ := by
      intro ℓ
      rw [← ha_sum ℓ i j]
      have hℓm : colOff ℓ + w ℓ ≤ m := by rw [← hcLen_eq ℓ]; exact hcLen_le_m ℓ
      refine Finset.sum_bij
        (fun t ht => (⟨t.val - colOff ℓ, by have := (hstrip_eq t ℓ).mp (Finset.mem_filter.mp ht).2; omega⟩ : Fin (w ℓ)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t1 h1 t2 h2 heq
        have ht1 := (hstrip_eq t1 ℓ).mp (Finset.mem_filter.mp h1).2
        have ht2 := (hstrip_eq t2 ℓ).mp (Finset.mem_filter.mp h2).2
        have hv := congrArg Fin.val heq; dsimp only at hv
        exact Fin.ext (by omega)
      · intro u _
        refine ⟨⟨colOff ℓ + u.val, by omega⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hstrip_eq ⟨colOff ℓ + u.val, by omega⟩ ℓ).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
        · exact Fin.ext (by dsimp only; omega)
      · intro t ht
        have hst : stripOf t = ℓ := (Finset.mem_filter.mp ht).2
        dsimp only [A]
        generalize_proofs hp1 hp2
        subst hst; rfl
    rw [Finset.sum_congr rfl fun ℓ _ => hfib ℓ, hXcol i j hij]
  -- Step 2: Split each row block i across its r i individual rows via exists_matrix_slice
  have hStep2 : ∀ i : Fin s, ∃ B : Fin (r i) → Fin (cLen i) → Fin s → ℕ,
      (∀ ρ t, ∑ j : Fin s, B ρ t j = 1) ∧
      (∀ ρ j, ∑ t : Fin (cLen i), B ρ t j = if i ≤ j then w j else 0) ∧
      (∀ t j, ∑ ρ : Fin (r i), B ρ t j = A ⟨t.val, lt_of_lt_of_le t.isLt (hcLen_le_m i)⟩ i j) := by
    intro i
    let u1 : Fin (cLen i) → ℕ := fun _ => 1
    let vi : Fin s → ℕ := fun j => if i ≤ j then w j else 0
    have hsum_u1 : ∑ _t : Fin (cLen i), u1 _t = cLen i := by simp [u1]
    have hsum_vi : ∑ j : Fin s, vi j = cLen i := by simp [vi, cLen, Finset.sum_filter]
    let Mi : Fin (cLen i) → Fin s → ℕ := fun t j =>
      A ⟨t.val, lt_of_lt_of_le t.isLt (hcLen_le_m i)⟩ i j
    have hMi_row : ∀ t : Fin (cLen i), ∑ j : Fin s, Mi t j = u1 t * r i := by
      intro t
      have hst : i ≤ stripOf ⟨t.val, lt_of_lt_of_le t.isLt (hcLen_le_m i)⟩ :=
        (hlt_cLen_iff ⟨t.val, lt_of_lt_of_le t.isLt (hcLen_le_m i)⟩ i).mp t.isLt
      simpa [Mi, u1] using hA_row ⟨t.val, lt_of_lt_of_le t.isLt (hcLen_le_m i)⟩ i hst
    have hMi_col : ∀ j : Fin s, ∑ t : Fin (cLen i), Mi t j = vi j * r i := by
      intro j
      by_cases hij : i ≤ j
      · have hsplit : ∑ t : Fin m, A t i j = ∑ t : Fin (cLen i), Mi t j := by
          have hfilt : ∑ t : Fin m, A t i j =
              ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < cLen i), A t i j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
            have hge : ¬ t.val < cLen i := by simpa [Finset.mem_filter] using ht
            have hlt : stripOf t < i := lt_of_not_ge (fun hle => hge ((hlt_cLen_iff t i).mpr hle))
            exact hA_zero t i j (Or.inr hlt)
          rw [hfilt]
          refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (cLen i)))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro t1 _ t2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin (cLen i) → ℕ) heq)
          · intro u _
            refine ⟨⟨u.val, lt_of_lt_of_le u.isLt (hcLen_le_m i)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩
          · intro t _; rfl
        rw [← hsplit, hA_sum i j hij]
        simp only [vi, if_pos hij]; ring
      · simp only [vi, if_neg hij, zero_mul]
        exact Finset.sum_eq_zero fun t _ => hA_zero _ i j (Or.inl (lt_of_not_ge hij))
    exact exists_matrix_slice u1 vi hsum_u1 hsum_vi Mi hMi_row hMi_col
  choose B hB_row hB_col hB_sum using hStep2
  -- Step 3: For each column strip j, pad to w j-regular m x m matrix and decompose into w j perms
  let P0 : Fin s → Fin m → Fin m → ℕ := fun j t u =>
    if hu : u.val < colH j then
      let i : Fin s := rowOf ⟨u.val, lt_of_lt_of_le hu (hcolH_le_R j)⟩
      if ht : t.val < cLen i then
        B i ⟨u.val - rowOff i, by have h := hrowOf ⟨u.val, lt_of_lt_of_le hu (hcolH_le_R j)⟩; dsimp only [i] at h ⊢; omega⟩
          ⟨t.val, ht⟩ j
      else 0
    else 0
  have hP0_col : ∀ (j : Fin s) (u : Fin m), u.val < colH j → ∑ t : Fin m, P0 j t u = w j := by
    intro j u hu
    let uR : Fin R := ⟨u.val, lt_of_lt_of_le hu (hcolH_le_R j)⟩
    let i : Fin s := rowOf uR
    have hij : i ≤ j := (hlt_colH_iff uR j).mp hu
    have hri := hrowOf uR
    have hri_lt : u.val - rowOff i < r i := by dsimp only [uR, i] at hri ⊢; omega
    have hfilt : ∑ t : Fin m, P0 j t u =
        ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < cLen i), P0 j t u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
      have hge : ¬ t.val < cLen i := by simpa [Finset.mem_filter] using ht
      simp [P0, hu, i, uR, hge]
    rw [hfilt]
    have hbi : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < cLen i), P0 j t u =
        ∑ t : Fin (cLen i), B i ⟨u.val - rowOff i, hri_lt⟩ t j := by
      refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (cLen i)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro t1 _ t2 _ heq; exact Fin.ext (congrArg (Fin.val : Fin (cLen i) → ℕ) heq)
      · intro t _
        refine ⟨⟨t.val, lt_of_lt_of_le t.isLt (hcLen_le_m i)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩
      · intro t ht
        have htc : t.val < cLen i := (Finset.mem_filter.mp ht).2
        simp only [P0, dif_pos hu, dif_pos htc, i, uR]
    rw [hbi, hB_col i ⟨u.val - rowOff i, hri_lt⟩ j, if_pos hij]
  have hP0_row : ∀ (j : Fin s) (t : Fin m), ∑ u : Fin m, P0 j t u = ∑ i : Fin s, A t i j := by
    intro j t
    have hfilt : ∑ u : Fin m, P0 j t u =
        ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < colH j), P0 j t u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
      have hge : ¬ u.val < colH j := by simpa [Finset.mem_filter] using hu
      simp [P0, hge]
    rw [hfilt]
    have hbyR : ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < colH j), P0 j t u =
        ∑ i ∈ Finset.univ.filter (· ≤ j), A t i j := by
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun u : Fin m => u.val < colH j))
        (t := Finset.univ.filter (· ≤ j))
        (g := fun u => if hu : u.val < colH j then rowOf ⟨u.val, lt_of_lt_of_le hu (hcolH_le_R j)⟩ else j)
        (f := fun u => P0 j t u)
        (fun u hu => by
          have hlt : u.val < colH j := (Finset.mem_filter.mp hu).2
          simp only [dif_pos hlt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hlt_colH_iff ⟨u.val, lt_of_lt_of_le hlt (hcolH_le_R j)⟩ j).mp hlt)).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≤ j := (Finset.mem_filter.mp hi).2
      have hri_le : rowOff i + r i ≤ colH j := by
        rw [← hcolH_eq i]
        exact Finset.sum_le_sum_of_subset fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 hij⟩
      have hri_m : rowOff i + r i ≤ m := le_trans hri_le (le_trans (hcolH_le_R j) hRm)
      by_cases ht : t.val < cLen i
      · rw [← hB_sum i ⟨t.val, ht⟩ j]
        refine Finset.sum_bij
          (fun u hu => (⟨u.val - rowOff i, by
            have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            have hu2 := (Finset.mem_filter.mp hu).2
            simp only [dif_pos hu1] at hu2
            have h := (hrowOf_eq ⟨u.val, lt_of_lt_of_le hu1 (hcolH_le_R j)⟩ i).mp hu2
            dsimp only at h; omega⟩ : Fin (r i)))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro u1 h1 u2 h2 heq
          have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hu2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hr1 := (Finset.mem_filter.mp h1).2; simp only [dif_pos hu1] at hr1
          have hr2 := (Finset.mem_filter.mp h2).2; simp only [dif_pos hu2] at hr2
          have hb1 := (hrowOf_eq ⟨u1.val, lt_of_lt_of_le hu1 (hcolH_le_R j)⟩ i).mp hr1
          have hb2 := (hrowOf_eq ⟨u2.val, lt_of_lt_of_le hu2 (hcolH_le_R j)⟩ i).mp hr2
          have hv := congrArg Fin.val heq; dsimp only at hv hb1 hb2
          exact Fin.ext (by omega)
        · intro ρ _
          have hltj : rowOff i + ρ.val < colH j := by omega
          refine ⟨⟨rowOff i + ρ.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          simp only [dif_pos hltj]
          exact (hrowOf_eq ⟨rowOff i + ρ.val, lt_of_lt_of_le hltj (hcolH_le_R j)⟩ i).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        · intro u hu
          have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hri := (Finset.mem_filter.mp hu).2; simp only [dif_pos hu1] at hri
          simp only [P0, dif_pos hu1]
          have hdep : ∀ (i' : Fin s) (hieq : i' = i) (h1 : u.val - rowOff i' < r i') (h2 : u.val - rowOff i < r i),
              (if ht' : t.val < cLen i' then B i' ⟨u.val - rowOff i', h1⟩ ⟨t.val, ht'⟩ j else 0) =
              B i ⟨u.val - rowOff i, h2⟩ ⟨t.val, ht⟩ j := by
            rintro _ rfl h1 h2; simp [ht]
          exact hdep _ hri _ _
      · have h0 : A t i j = 0 := hA_zero t i j (Or.inr (lt_of_not_ge (fun hle => ht ((hlt_cLen_iff t i).mpr hle))))
        rw [h0]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hri := (Finset.mem_filter.mp hu).2; simp only [dif_pos hu1] at hri
        simp only [P0, dif_pos hu1, hri, dif_neg ht]
    rw [hbyR]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hgt : j < i := lt_of_not_ge (by simpa [Finset.mem_filter] using hi)
    exact hA_zero t i j (Or.inl hgt)
  have hStep3 : ∀ j : Fin s, ∃ τ : Fin (w j) → Equiv.Perm (Fin m),
      ∀ (t u : Fin m), u.val < colH j →
        (Finset.univ.filter (fun v : Fin (w j) => τ v t = u)).card = P0 j t u := by
    intro j
    have hHj_le : colH j ≤ m := le_trans (hcolH_le_R j) hRm
    by_cases hfull : colH j = m
    · have hrow : ∀ t : Fin m, ∑ u : Fin m, P0 j t u = w j := by
        intro t
        have hle : ∑ u : Fin m, P0 j t u ≤ w j := by rw [hP0_row j t]; exact hA_col t j
        have htot : ∑ t' : Fin m, ∑ u : Fin m, P0 j t' u = ∑ _t' : Fin m, w j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => hP0_col j u (by omega)
        by_contra hne
        have hlt : ∑ u : Fin m, P0 j t u < w j := by omega
        have hsum_lt := Finset.sum_lt_sum (f := fun t' => ∑ u : Fin m, P0 j t' u)
          (g := fun _ => w j) (fun t' _ => by rw [hP0_row j t']; exact hA_col t' j)
          ⟨t, Finset.mem_univ _, hlt⟩
        omega
      obtain ⟨τ, hτ⟩ := exists_regular_matrix_decomp (P0 j) hrow (fun u => hP0_col j u (by omega))
      exact ⟨τ, fun t u _ => hτ t u⟩
    · let slack : ℕ → ℕ := fun t => if ht : t < m then w j - ∑ u : Fin m, P0 j ⟨t, ht⟩ u else 0
      have hslack_sum : ∑ t ∈ Finset.range m, slack t = (m - colH j) * w j := by
        rw [← Fin.sum_univ_eq_sum_range]
        have hadd : (∑ t : Fin m, slack t.val) + ∑ t : Fin m, ∑ u : Fin m, P0 j t u = m * w j := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ t : Fin m, slack t.val + ∑ u : Fin m, P0 j t u = w j := by
            intro t
            have hle : ∑ u : Fin m, P0 j t u ≤ w j := by rw [hP0_row j t]; exact hA_col t j
            have hmk : (⟨t.val, t.isLt⟩ : Fin m) = t := Fin.eta t _
            simp only [slack, dif_pos t.isLt, hmk]; omega
          simp [h1]
        have hP0_tot : ∑ t : Fin m, ∑ u : Fin m, P0 j t u = colH j * w j := by
          rw [Finset.sum_comm]
          have hsub : ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < colH j), ∑ t : Fin m, P0 j t u =
              ∑ u : Fin m, ∑ t : Fin m, P0 j t u :=
            Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => by
              have hge : ¬ u.val < colH j := by simpa [Finset.mem_filter] using hu
              exact Finset.sum_eq_zero fun t _ => by simp [P0, hge]
          have h1 : ∑ u : Fin m, ∑ t : Fin m, P0 j t u =
              ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < colH j), w j := by
            rw [← hsub]
            exact Finset.sum_congr rfl fun u hu => hP0_col j u (Finset.mem_filter.mp hu).2
          rw [h1, Finset.sum_const, smul_eq_mul]
          congr 1
          have hbi : (Finset.univ.filter (fun u : Fin m => u.val < colH j)).card =
              (Finset.range (colH j)).card := by
            refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
            · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro a ha; exact ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
          rw [hbi, Finset.card_range]
        have hsub : (m - colH j) * w j = m * w j - colH j * w j := Nat.sub_mul m (colH j) (w j)
        omega
      obtain ⟨W, _, hW_row, hW_col⟩ := exists_cyclic_weight (m - colH j) m (w j) (by omega) slack hslack_sum
      let P : Fin m → Fin m → ℕ := fun t u =>
        if u.val < colH j then P0 j t u else W t.val (u.val - colH j)
      have hP_row : ∀ t : Fin m, ∑ u : Fin m, P t u = w j := by
        intro t
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin m => u.val < colH j)]
        have h1 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < colH j), P t u =
            ∑ u : Fin m, P0 j t u := by
          have h2 := Finset.sum_congr rfl fun u (hu : u ∈ Finset.univ.filter (fun u : Fin m => u.val < colH j)) =>
            show P t u = P0 j t u by simp [P, (Finset.mem_filter.mp hu).2]
          rw [h2]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
          have hge : ¬ u.val < colH j := by simpa [Finset.mem_filter] using hu
          simp [hge]
        have h2 : ∑ u ∈ Finset.univ.filter (fun u : Fin m => ¬ u.val < colH j), P t u =
            slack t.val := by
          rw [← hW_row t.val]
          refine Finset.sum_nbij (fun u => u.val - colH j) ?_ ?_ ?_ ?_
          · intro u hu; have := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr (by omega)
          · intro u1 h1 u2 h2 heq
            have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2
            dsimp only at heq; exact Fin.ext (by omega)
          · intro a ha
            have halt : a < m - colH j := Finset.mem_range.mp ha
            refine ⟨⟨colH j + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              by dsimp only; omega⟩
          · intro u hu
            have hge := (Finset.mem_filter.mp hu).2
            simp [P, hge]
        have hle : ∑ u : Fin m, P0 j t u ≤ w j := by rw [hP0_row j t]; exact hA_col t j
        have hmk : (⟨t.val, t.isLt⟩ : Fin m) = t := Fin.eta t _
        rw [h1, h2]; simp only [slack, dif_pos t.isLt, hmk]; omega
      have hP_col : ∀ u : Fin m, ∑ t : Fin m, P t u = w j := by
        intro u
        by_cases hu : u.val < colH j
        · simpa [P, hu] using hP0_col j u hu
        · have heq : ∑ t : Fin m, P t u = ∑ t ∈ Finset.range m, W t (u.val - colH j) := by
            rw [← Fin.sum_univ_eq_sum_range (fun t => W t (u.val - colH j)) m]
            exact Finset.sum_congr rfl fun t _ => by simp [P, hu]
          rw [heq]; exact hW_col (u.val - colH j) (by omega)
      obtain ⟨τ, hτ⟩ := exists_regular_matrix_decomp P hP_row hP_col
      refine ⟨τ, fun t u hu => ?_⟩
      simpa [P, hu] using hτ t u
  choose τ hτ using hStep3
  -- Assemble the proper coloring and check color class sizes = μ.colLen t
  have hcell_lt : ∀ x : μ.Cell, x.val.1 < R ∧ x.val.2 < m := by
    intro x
    obtain ⟨i, j, _, _, hi2, _, hj2⟩ := (hμ x.val).mp x.property
    have h1 : rowOff i + r i ≤ R := by rw [← hcolH_eq i]; exact hcolH_le_R i
    have h2 : colOff j + w j ≤ m := by rw [← hcLen_eq j]; exact hcLen_le_m j
    dsimp only [rowOff, colOff] at h1 h2
    exact ⟨by omega, by omega⟩
  have hcell_colH : ∀ x : μ.Cell, x.val.1 < colH (stripOf ⟨x.val.2, (hcell_lt x).2⟩) := by
    intro x
    obtain ⟨i, j, hij, hi1, hi2, hj1, hj2⟩ := (hμ x.val).mp x.property
    have hj_eq : stripOf ⟨x.val.2, (hcell_lt x).2⟩ = j :=
      (hstrip_eq ⟨x.val.2, (hcell_lt x).2⟩ j).mpr ⟨hj1, hj2⟩
    rw [hj_eq]
    have h1 : rowOff i + r i ≤ colH j := by
      rw [← hcolH_eq i]
      exact Finset.sum_le_sum_of_subset fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp ha).2 hij⟩
    dsimp only [rowOff] at h1; omega
  let colorFn : μ.Cell → ℕ := fun x =>
    let j : Fin s := stripOf ⟨x.val.2, (hcell_lt x).2⟩
    let v : Fin (w j) := ⟨x.val.2 - colOff j, by have h := hstrip ⟨x.val.2, (hcell_lt x).2⟩; dsimp only [j] at h ⊢; omega⟩
    let u : Fin m := ⟨x.val.1, lt_of_lt_of_le (hcell_lt x).1 hRm⟩
    ((τ j v).symm u).val
  have hcolor_eq : ∀ (x : μ.Cell) (j : Fin s) (hj : stripOf ⟨x.val.2, (hcell_lt x).2⟩ = j)
      (v : Fin (w j)) (hv : v.val = x.val.2 - colOff j),
      colorFn x = ((τ j v).symm ⟨x.val.1, lt_of_lt_of_le (hcell_lt x).1 hRm⟩).val := by
    intro x j hj v hv
    dsimp only [colorFn]
    generalize_proofs hp1 hp2
    subst hj
    have hv_eq : (⟨x.val.2 - colOff (stripOf ⟨x.val.2, hp1⟩), hp2⟩ : Fin (w (stripOf ⟨x.val.2, hp1⟩))) = v :=
      Fin.ext hv.symm
    rw [hv_eq]
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk colorFn (by
    intro x y hxy hcol
    rw [adj_iff] at hxy
    rcases hxy with ⟨hne, hr_eq | hc_eq⟩
    · -- Same row: use ∑_j P0 j t u ≤ 1
      let j1 : Fin s := stripOf ⟨x.val.2, (hcell_lt x).2⟩
      let j2 : Fin s := stripOf ⟨y.val.2, (hcell_lt y).2⟩
      let v1 : Fin (w j1) := ⟨x.val.2 - colOff j1, by have h := hstrip ⟨x.val.2, (hcell_lt x).2⟩; dsimp only [j1] at h ⊢; omega⟩
      let v2 : Fin (w j2) := ⟨y.val.2 - colOff j2, by have h := hstrip ⟨y.val.2, (hcell_lt y).2⟩; dsimp only [j2] at h ⊢; omega⟩
      let u1 : Fin m := ⟨x.val.1, lt_of_lt_of_le (hcell_lt x).1 hRm⟩
      let u2 : Fin m := ⟨y.val.1, lt_of_lt_of_le (hcell_lt y).1 hRm⟩
      have hu_eq : u1 = u2 := Fin.ext hr_eq
      let t : Fin m := (τ j1 v1).symm u1
      have ht2 : (τ j2 v2).symm u1 = t := Fin.ext (by
        have h1 : ((τ j1 v1).symm u1).val = ((τ j2 v2).symm u2).val := hcol
        rw [← hu_eq] at h1; exact h1.symm)
      have hτ1 : τ j1 v1 t = u1 := by simp [t]
      have hτ2 : τ j2 v2 t = u1 := by rw [← ht2]; simp
      have hP1 : 1 ≤ P0 j1 t u1 := by
        rw [← hτ j1 t u1 (hcell_colH x)]
        exact Finset.card_pos.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ1⟩⟩
      have hP2 : 1 ≤ P0 j2 t u1 := by
        have hcolH2 : u1.val < colH j2 := by show x.val.1 < colH j2; rw [hr_eq]; exact hcell_colH y
        rw [← hτ j2 t u1 hcolH2]
        exact Finset.card_pos.mpr ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ2⟩⟩
      have hri_lt_x : u1.val - rowOff (rowOf ⟨u1.val, (hcell_lt x).1⟩) < r (rowOf ⟨u1.val, (hcell_lt x).1⟩) := by
        have h := hrowOf ⟨u1.val, (hcell_lt x).1⟩; dsimp only at h; omega
      have hsum_le1 : ∀ k1 k2 : Fin s, k1 ≠ k2 → P0 k1 t u1 + P0 k2 t u1 ≤ 1 := by
        intro k1 k2 hk
        let i : Fin s := rowOf ⟨u1.val, (hcell_lt x).1⟩
        have hle_i : ∀ k : Fin s, P0 k t u1 ≤
            if ht : t.val < cLen i then B i ⟨u1.val - rowOff i, hri_lt_x⟩ ⟨t.val, ht⟩ k else 0 := by
          intro k
          simp only [P0]
          split_ifs with h1 h2 <;> simp [i]
        by_cases ht : t.val < cLen i
        · have h1 := hle_i k1; have h2 := hle_i k2
          simp only [dif_pos ht] at h1 h2
          have hpair : B i ⟨u1.val - rowOff i, hri_lt_x⟩ ⟨t.val, ht⟩ k1 +
              B i ⟨u1.val - rowOff i, hri_lt_x⟩ ⟨t.val, ht⟩ k2 ≤
              ∑ k : Fin s, B i ⟨u1.val - rowOff i, hri_lt_x⟩ ⟨t.val, ht⟩ k :=
            Finset.add_le_sum (s := Finset.univ)
              (f := fun k => B i ⟨u1.val - rowOff i, hri_lt_x⟩ ⟨t.val, ht⟩ k)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k1) (Finset.mem_univ k2) hk
          rw [hB_row] at hpair; omega
        · have h1 := hle_i k1; have h2 := hle_i k2
          simp only [dif_neg ht] at h1 h2; omega
      by_cases hj : j1 = j2
      · have hv_eq : v1.val = v2.val := by
          have hP_le1 : P0 j1 t u1 ≤ 1 := by
            have hu1_lt : u1.val < colH j1 := hcell_colH x
            simp only [P0, dif_pos hu1_lt]
            split_ifs with ht
            · have := Finset.single_le_sum
                (f := fun k => B (rowOf ⟨u1.val, lt_of_lt_of_le hu1_lt (hcolH_le_R j1)⟩)
                  ⟨u1.val - rowOff (rowOf ⟨u1.val, lt_of_lt_of_le hu1_lt (hcolH_le_R j1)⟩),
                    by have h := hrowOf ⟨u1.val, lt_of_lt_of_le hu1_lt (hcolH_le_R j1)⟩; dsimp only at h; omega⟩
                  ⟨t.val, ht⟩ k)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j1)
              rw [hB_row] at this; exact this
            · omega
          have hcard_le1 : (Finset.univ.filter (fun v : Fin (w j1) => τ j1 v t = u1)).card ≤ 1 := by
            rw [hτ j1 t u1 (hcell_colH x)]; exact hP_le1
          let v2' : Fin (w j1) := ⟨v2.val, by rw [hj]; exact v2.isLt⟩
          have hτ2' : τ j1 v2' t = u1 := by
            have hstep : ∀ (a b : Fin s) (hab : a = b) (vb : Fin (w b)),
                τ b vb t = u1 → τ a ⟨vb.val, by rw [hab]; exact vb.isLt⟩ t = u1 := by
              rintro a _ rfl vb hvb; exact hvb
            exact hstep j1 j2 hj v2 hτ2
          have hv12 : v1 = v2' := Finset.card_le_one.mp hcard_le1
            v1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hτ1⟩)
            v2' (Finset.mem_filter.mpr ⟨Finset.mem_univ v2', hτ2'⟩)
          exact congrArg Fin.val hv12
        have hx2 := hstrip ⟨x.val.2, (hcell_lt x).2⟩
        have hy2 := hstrip ⟨y.val.2, (hcell_lt y).2⟩
        have hc2 : x.val.2 = y.val.2 := by
          dsimp only [v1, v2] at hv_eq
          have hco : colOff j1 = colOff j2 := congrArg colOff hj
          dsimp only [j1, j2] at hx2 hy2 hco hv_eq
          omega
        exact hne (Subtype.ext (Prod.ext hr_eq hc2))
      · have := hsum_le1 j1 j2 hj; omega
    · -- Same column: injectivity of (τ j v).symm
      have hj_eq : stripOf ⟨x.val.2, (hcell_lt x).2⟩ = stripOf ⟨y.val.2, (hcell_lt y).2⟩ := by
        congr 1; exact Fin.ext hc_eq
      let j := stripOf ⟨x.val.2, (hcell_lt x).2⟩
      let v : Fin (w j) := ⟨x.val.2 - colOff j, by have h := hstrip ⟨x.val.2, (hcell_lt x).2⟩; dsimp only [j] at h ⊢; omega⟩
      have hcx : colorFn x = ((τ j v).symm ⟨x.val.1, lt_of_lt_of_le (hcell_lt x).1 hRm⟩).val :=
        hcolor_eq x j rfl v rfl
      have hcy : colorFn y = ((τ j v).symm ⟨y.val.1, lt_of_lt_of_le (hcell_lt y).1 hRm⟩).val :=
        hcolor_eq y j hj_eq.symm v (by dsimp only [v]; rw [hc_eq])
      have hsame : ((τ j v).symm ⟨x.val.1, lt_of_lt_of_le (hcell_lt x).1 hRm⟩).val =
          ((τ j v).symm ⟨y.val.1, lt_of_lt_of_le (hcell_lt y).1 hRm⟩).val :=
        hcx.symm.trans (hcol.trans hcy)
      have hu := (τ j v).symm.injective (Fin.ext hsame)
      exact hne (Subtype.ext (Prod.ext (congrArg Fin.val hu) hc_eq)))
  refine cdsColorable_of_colLen_coloring μ C fun t => ?_
  rw [hcolLen_eq t]
  let F : Finset μ.Cell := Finset.univ.filter (fun x : μ.Cell => C x = t)
  have hset : C.colorClass t = (F : Set μ.Cell) := by
    ext x; simp [F, SimpleGraph.Coloring.colorClass]
  rw [hset, Set.ncard_coe_finset]
  split_ifs with ht
  · let tm : Fin m := ⟨t, ht⟩
    have hF_sum : F.card = ∑ j : Fin s, ∑ u : Fin m, P0 j tm u := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x : μ.Cell => stripOf ⟨x.val.2, (hcell_lt x).2⟩)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x : μ.Cell => (⟨x.val.1, lt_of_lt_of_le (hcell_lt x).1 hRm⟩ : Fin m))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u.val < colH j
      · rw [← hτ j tm u hu]
        refine Finset.card_bij
          (fun x hx => (⟨x.val.2 - colOff j, by
            have hj := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hs := (hstrip_eq ⟨x.val.2, (hcell_lt x).2⟩ j).mp hj; dsimp only at hs; omega⟩ : Fin (w j)))
          ?_ ?_ ?_
        · intro x hx
          have hxu : (⟨x.val.1, lt_of_lt_of_le (hcell_lt x).1 hRm⟩ : Fin m) = u :=
            (Finset.mem_filter.mp hx).2
          have hxj : stripOf ⟨x.val.2, (hcell_lt x).2⟩ = j :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hxt : colorFn x = t := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          let vx : Fin (w j) := ⟨x.val.2 - colOff j, by have hs := (hstrip_eq ⟨x.val.2, (hcell_lt x).2⟩ j).mp hxj; dsimp only at hs; omega⟩
          have hce := hcolor_eq x j hxj vx rfl
          have hsym : (τ j vx).symm u = tm := by
            apply Fin.ext
            rw [← hxu]
            exact hce.symm.trans hxt
          simpa using (congrArg (τ j vx) hsym).symm
        · intro x1 h1 x2 h2 heq
          have hxu1 : x1.val.1 = u.val := congrArg Fin.val (Finset.mem_filter.mp h1).2
          have hxu2 : x2.val.1 = u.val := congrArg Fin.val (Finset.mem_filter.mp h2).2
          have hxj1 := (hstrip_eq ⟨x1.val.2, (hcell_lt x1).2⟩ j).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hxj2 := (hstrip_eq ⟨x2.val.2, (hcell_lt x2).2⟩ j).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hv := congrArg Fin.val heq; dsimp only at hv hxj1 hxj2
          exact Subtype.ext (Prod.ext (by omega) (by omega))
        · intro v hv
          have hτv : τ j v tm = u := (Finset.mem_filter.mp hv).2
          have huR : u.val < R := lt_of_lt_of_le hu (hcolH_le_R j)
          let i : Fin s := rowOf ⟨u.val, huR⟩
          have hij : i ≤ j := (hlt_colH_iff ⟨u.val, huR⟩ j).mp hu
          have hri := hrowOf ⟨u.val, huR⟩
          have hmem : (u.val, colOff j + v.val) ∈ μ :=
            (hμ (u.val, colOff j + v.val)).mpr ⟨i, j, hij, hri.1, hri.2, by dsimp only [colOff]; omega, by dsimp only [colOff]; omega⟩
          let x : μ.Cell := ⟨(u.val, colOff j + v.val), hmem⟩
          have hxj : stripOf ⟨x.val.2, (hcell_lt x).2⟩ = j :=
            (hstrip_eq ⟨colOff j + v.val, (hcell_lt x).2⟩ j).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
          refine ⟨x, ?_, Fin.ext (by dsimp only [x]; omega)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hxj⟩, Fin.ext rfl⟩
          show colorFn x = t
          have hce := hcolor_eq x j hxj v (by dsimp only [x]; omega)
          have hsym : (τ j v).symm u = tm := by rw [← hτv]; simp
          exact hce.trans (congrArg Fin.val hsym)
      · have h0 : P0 j tm u = 0 := by simp [P0, hu]
        rw [h0]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => ?_)
        intro hxu
        have hxj : stripOf ⟨x.val.2, (hcell_lt x).2⟩ = j := (Finset.mem_filter.mp hx).2
        have hc := hcell_colH x
        rw [hxj] at hc
        have hxv : x.val.1 = u.val := congrArg Fin.val hxu
        omega
    rw [hF_sum]
    calc ∑ j : Fin s, ∑ u : Fin m, P0 j tm u
        = ∑ j : Fin s, ∑ i : Fin s, A tm i j := Finset.sum_congr rfl fun j _ => hP0_row j tm
      _ = ∑ i : Fin s, ∑ j : Fin s, A tm i j := Finset.sum_comm
      _ = ∑ i : Fin s, if i ≤ stripOf tm then r i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hi
          · exact hA_row tm i hi
          · exact Finset.sum_eq_zero fun j _ => hA_zero tm i j (Or.inr (lt_of_not_ge hi))
      _ = colH (stripOf tm) := by rw [← Finset.sum_filter]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => ?_)
    show colorFn x ≠ t
    have hlt : colorFn x < m := ((τ _ _).symm _).isLt
    omega

/- ### 4. Universal Layer-0 zero-elimination and 3-integer octahedral theorem -/

private theorem layer0_zero_elim {s : ℕ} (hs : 0 < s) (r0 : ℤ) (w : Fin s → ℤ)
    (C : Fin s → Fin s → ℤ)
    (hw : ∀ j, 0 ≤ w j)
    (hCle : ∀ j l, C j l ≤ w j * w l)
    (hC0r : ∀ l, C ⟨0, hs⟩ l = w ⟨0, hs⟩ * w l)
    (hC0c : ∀ j, C j ⟨0, hs⟩ = w j * w ⟨0, hs⟩)
    (hrow : ∀ j, r0 * w j ≤ ∑ l : Fin s, C j l)
    (hcol : ∀ l, r0 * w l ≤ ∑ j : Fin s, C j l)
    (h0free : ∀ (J L : Finset (Fin s)), ⟨0, hs⟩ ∉ J → ⟨0, hs⟩ ∉ L →
      0 ≤ r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
        ∑ j ∈ J, ∑ l ∈ L, C j l) :
    ∀ (J L : Finset (Fin s)),
      0 ≤ r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
        ∑ j ∈ J, ∑ l ∈ L, C j l := by
  classical
  let z0 : Fin s := ⟨0, hs⟩
  have hcol_trick : ∀ (J L : Finset (Fin s)), (∑ l ∈ L, w l) ≤ r0 →
      0 ≤ r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
        ∑ j ∈ J, ∑ l ∈ L, C j l := by
    intro J L hLr0
    have hM : (∑ k : Fin s, w k) - ∑ j ∈ J, w j = ∑ j ∈ Jᶜ, w j := by
      have := Finset.sum_add_sum_compl J w; linarith
    have hCsplit : (∑ j ∈ J, ∑ l ∈ L, C j l) + (∑ j ∈ Jᶜ, ∑ l ∈ L, C j l) =
        ∑ l ∈ L, ∑ j : Fin s, C j l := by
      rw [Finset.sum_add_sum_compl J (fun j => ∑ l ∈ L, C j l), Finset.sum_comm]
    have hC_ge : r0 * (∑ l ∈ L, w l) ≤ ∑ l ∈ L, ∑ j : Fin s, C j l := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ => hcol l
    have hC_le : (∑ j ∈ Jᶜ, ∑ l ∈ L, C j l) ≤ (∑ j ∈ Jᶜ, w j) * (∑ l ∈ L, w l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => hCle j l
    have hJc_nn : 0 ≤ ∑ j ∈ Jᶜ, w j := Finset.sum_nonneg fun j _ => hw j
    have hprod : 0 ≤ (∑ j ∈ Jᶜ, w j) * (r0 - ∑ l ∈ L, w l) := mul_nonneg hJc_nn (by linarith)
    have hid : r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
        ∑ j ∈ J, ∑ l ∈ L, C j l =
        ((∑ l ∈ L, ∑ j : Fin s, C j l) - r0 * (∑ l ∈ L, w l)) +
        ((∑ j ∈ Jᶜ, w j) * (∑ l ∈ L, w l) - ∑ j ∈ Jᶜ, ∑ l ∈ L, C j l) +
        (∑ j ∈ Jᶜ, w j) * (r0 - ∑ l ∈ L, w l) := by
      rw [hM, ← hCsplit]; ring
    linarith
  have hrow_trick : ∀ (J L : Finset (Fin s)), (∑ j ∈ J, w j) ≤ r0 →
      0 ≤ r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
        ∑ j ∈ J, ∑ l ∈ L, C j l := by
    intro J L hJr0
    have hM : (∑ k : Fin s, w k) - ∑ l ∈ L, w l = ∑ l ∈ Lᶜ, w l := by
      have := Finset.sum_add_sum_compl L w; linarith
    have hCsplit : (∑ j ∈ J, ∑ l ∈ L, C j l) + (∑ j ∈ J, ∑ l ∈ Lᶜ, C j l) =
        ∑ j ∈ J, ∑ l : Fin s, C j l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_add_sum_compl L (fun l => C j l)
    have hC_ge : r0 * (∑ j ∈ J, w j) ≤ ∑ j ∈ J, ∑ l : Fin s, C j l := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hrow j
    have hC_le : (∑ j ∈ J, ∑ l ∈ Lᶜ, C j l) ≤ (∑ j ∈ J, w j) * (∑ l ∈ Lᶜ, w l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => hCle j l
    have hLc_nn : 0 ≤ ∑ l ∈ Lᶜ, w l := Finset.sum_nonneg fun l _ => hw l
    have hprod : 0 ≤ (∑ l ∈ Lᶜ, w l) * (r0 - ∑ j ∈ J, w j) := mul_nonneg hLc_nn (by linarith)
    have hid : r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
        ∑ j ∈ J, ∑ l ∈ L, C j l =
        ((∑ j ∈ J, ∑ l : Fin s, C j l) - r0 * (∑ j ∈ J, w j)) +
        ((∑ j ∈ J, w j) * (∑ l ∈ Lᶜ, w l) - ∑ j ∈ J, ∑ l ∈ Lᶜ, C j l) +
        (∑ l ∈ Lᶜ, w l) * (r0 - ∑ j ∈ J, w j) := by
      have hM' : (∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l) =
          (∑ l ∈ Lᶜ, w l) - (∑ j ∈ J, w j) := by linarith
      rw [hM', ← hCsplit]; ring
    linarith
  have hnoJ0 : ∀ (J L : Finset (Fin s)), z0 ∉ J →
      0 ≤ r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
        ∑ j ∈ J, ∑ l ∈ L, C j l := by
    intro J L hJ0
    by_cases hL0 : z0 ∈ L
    · by_cases hJr0 : (∑ j ∈ J, w j) ≤ r0
      · exact hrow_trick J L hJr0
      · let L' := L.erase z0
        have hL_sum : ∑ l ∈ L, w l = w z0 + ∑ l ∈ L', w l :=
          (Finset.add_sum_erase L w hL0).symm
        have hC_sum : ∑ j ∈ J, ∑ l ∈ L, C j l =
            (∑ j ∈ J, w j) * w z0 + ∑ j ∈ J, ∑ l ∈ L', C j l := by
          have h1 : ∑ j ∈ J, ∑ l ∈ L, C j l =
              ∑ j ∈ J, (C j z0 + ∑ l ∈ L', C j l) :=
            Finset.sum_congr rfl fun j _ => (Finset.add_sum_erase L (fun l => C j l) hL0).symm
          rw [h1, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun j _ => hC0c j
        have hbase := h0free J L' hJ0 (Finset.notMem_erase z0 L)
        have hprod : 0 ≤ w z0 * ((∑ j ∈ J, w j) - r0) := mul_nonneg (hw z0) (by linarith)
        have hid : r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
            ∑ j ∈ J, ∑ l ∈ L, C j l =
            (r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L', w l)) +
              ∑ j ∈ J, ∑ l ∈ L', C j l) + w z0 * ((∑ j ∈ J, w j) - r0) := by
          rw [hL_sum, hC_sum]; ring
        linarith
    · exact h0free J L hJ0 hL0
  intro J L
  by_cases hJ0 : z0 ∈ J
  · by_cases hLr0 : (∑ l ∈ L, w l) ≤ r0
    · exact hcol_trick J L hLr0
    · let J' := J.erase z0
      have hJ_sum : ∑ j ∈ J, w j = w z0 + ∑ j ∈ J', w j :=
        (Finset.add_sum_erase J w hJ0).symm
      have hC_sum : ∑ j ∈ J, ∑ l ∈ L, C j l =
          w z0 * (∑ l ∈ L, w l) + ∑ j ∈ J', ∑ l ∈ L, C j l := by
        rw [← Finset.add_sum_erase J (fun j => ∑ l ∈ L, C j l) hJ0]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => hC0r l
      have hbase := hnoJ0 J' L (Finset.notMem_erase z0 J)
      have hprod : 0 ≤ w z0 * ((∑ l ∈ L, w l) - r0) := mul_nonneg (hw z0) (by linarith)
      have hid : r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J, w j) - (∑ l ∈ L, w l)) +
          ∑ j ∈ J, ∑ l ∈ L, C j l =
          (r0 * ((∑ k : Fin s, w k) - (∑ j ∈ J', w j) - (∑ l ∈ L, w l)) +
            ∑ j ∈ J', ∑ l ∈ L, C j l) + w z0 * ((∑ l ∈ L, w l) - r0) := by
        rw [hJ_sum, hC_sum]; ring
      linarith
  · exact hnoJ0 J L hJ0

private theorem exists_int_octagon_2d
    (La Ua Lb Ub L1 U1 Ld Ud : ℤ)
    (h1 : La ≤ Ua) (h2 : Lb ≤ Ub) (h3 : L1 ≤ U1) (h4 : Ld ≤ Ud)
    (h5 : L1 ≤ Ua + Ub) (h6 : La + Lb ≤ U1)
    (h7 : Ld ≤ Ua - Lb) (h8 : La - Ub ≤ Ud)
    (h9 : L1 + Ld ≤ 2 * Ua) (h10 : 2 * La ≤ U1 + Ud)
    (h11 : L1 - Ud ≤ 2 * Ub) (h12 : 2 * Lb ≤ U1 - Ld)
    (h13 : L1 + Ld + 1 ≤ U1 + Ud) :
    ∃ a b : ℤ,
      La ≤ a ∧ a ≤ Ua ∧ Lb ≤ b ∧ b ≤ Ub ∧
      L1 ≤ a + b ∧ a + b ≤ U1 ∧ Ld ≤ a - b ∧ a - b ≤ Ud := by
  let Slo : ℤ := max (max L1 (La + Lb)) (max (2 * La - Ud) (Ld + 2 * Lb))
  let Shi : ℤ := min (min U1 (Ua + Ub)) (min (2 * Ua - Ld) (Ud + 2 * Ub))
  have hSlo_le : Slo ≤ Shi := by
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact le_min (le_min h3 h5) (le_min (by omega) (by omega))
    · exact le_min (le_min h6 (by omega)) (le_min (by omega) (by omega))
    · exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
    · exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hlo_hi : ∀ x : ℤ, Slo ≤ x → x ≤ Shi →
      max (max Ld (2 * La - x)) (x - 2 * Ub) ≤ min (min Ud (2 * Ua - x)) (x - 2 * Lb) := by
    intro x hx1 hx2
    have hL1x : L1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx1
    have habx : La + Lb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx1
    have hax : 2 * La - Ud ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx1
    have hbx : Ld + 2 * Lb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx1
    have hxU1 : x ≤ U1 := le_trans hx2 (le_trans (min_le_left _ _) (min_le_left _ _))
    have hxab : x ≤ Ua + Ub := le_trans hx2 (le_trans (min_le_left _ _) (min_le_right _ _))
    have hxa : x ≤ 2 * Ua - Ld := le_trans hx2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hxb : x ≤ Ud + 2 * Ub := le_trans hx2 (le_trans (min_le_right _ _) (min_le_right _ _))
    refine max_le (max_le ?_ ?_) ?_
    · exact le_min (le_min h4 (by omega)) (by omega)
    · exact le_min (le_min (by omega) (by omega)) (by omega)
    · exact le_min (le_min (by omega) (by omega)) (by omega)
  have hstep : ∃ s d : ℤ,
      Slo ≤ s ∧ s ≤ Shi ∧
      max (max Ld (2 * La - s)) (s - 2 * Ub) ≤ d ∧
      d ≤ min (min Ud (2 * Ua - s)) (s - 2 * Lb) ∧
      (d - s) % 2 = 0 := by
    set lo0 : ℤ := max (max Ld (2 * La - Slo)) (Slo - 2 * Ub) with hlo0_def
    set hi0 : ℤ := min (min Ud (2 * Ua - Slo)) (Slo - 2 * Lb) with hhi0_def
    have h0 : lo0 ≤ hi0 := hlo_hi Slo le_rfl hSlo_le
    by_cases hlt : lo0 < hi0
    · by_cases hev : (lo0 - Slo) % 2 = 0
      · exact ⟨Slo, lo0, le_rfl, hSlo_le, le_rfl, h0, hev⟩
      · exact ⟨Slo, lo0 + 1, le_rfl, hSlo_le, by omega, by omega, by omega⟩
    · by_cases hev : (lo0 - Slo) % 2 = 0
      · exact ⟨Slo, lo0, le_rfl, hSlo_le, le_rfl, h0, hev⟩
      · have hEq : lo0 = hi0 := le_antisymm h0 (not_lt.mp hlt)
        have hlo_ge1 : Ld ≤ lo0 := le_trans (le_max_left _ _) (le_max_left _ _)
        have hlo_ge2 : 2 * La - Slo ≤ lo0 := le_trans (le_max_right _ _) (le_max_left _ _)
        have hlo_ge3 : Slo - 2 * Ub ≤ lo0 := le_max_right _ _
        have hhi_le1 : hi0 ≤ Ud := le_trans (min_le_left _ _) (min_le_left _ _)
        have hhi_le2 : hi0 ≤ 2 * Ua - Slo := le_trans (min_le_left _ _) (min_le_right _ _)
        have hhi_le3 : hi0 ≤ Slo - 2 * Lb := min_le_right _ _
        have hne2 : lo0 ≠ 2 * La - Slo := by intro h; rw [h] at hev; omega
        have hne3 : lo0 ≠ Slo - 2 * Ub := by intro h; rw [h] at hev; omega
        have hne4 : hi0 ≠ 2 * Ua - Slo := by intro h; rw [hEq, h] at hev; omega
        have hne5 : hi0 ≠ Slo - 2 * Lb := by intro h; rw [hEq, h] at hev; omega
        have hlo_eq_Ld : lo0 = Ld := by
          rcases max_choice (max Ld (2 * La - Slo)) (Slo - 2 * Ub) with h | h
          · rcases max_choice Ld (2 * La - Slo) with h' | h'
            · exact (hlo0_def.trans h).trans h'
            · exact absurd ((hlo0_def.trans h).trans h') hne2
          · exact absurd (hlo0_def.trans h) hne3
        have hhi_eq_Ud : hi0 = Ud := by
          rcases min_choice (min Ud (2 * Ua - Slo)) (Slo - 2 * Lb) with h | h
          · rcases min_choice Ud (2 * Ua - Slo) with h' | h'
            · exact (hhi0_def.trans h).trans h'
            · exact absurd ((hhi0_def.trans h).trans h') hne4
          · exact absurd (hhi0_def.trans h) hne5
        have hLd_Ud : Ld = Ud := by omega
        have hSlo_eq_L1 : Slo = L1 := by
          have hlt2 : La + Lb < Slo := by omega
          have hlt3 : 2 * La - Ud < Slo := by omega
          have hlt4 : Ld + 2 * Lb < Slo := by omega
          have h_choice : Slo = L1 ∨ Slo = La + Lb ∨ Slo = 2 * La - Ud ∨ Slo = Ld + 2 * Lb := by
            rcases max_choice (max L1 (La + Lb)) (max (2 * La - Ud) (Ld + 2 * Lb)) with h | h
            · rcases max_choice L1 (La + Lb) with h' | h'
              · exact Or.inl (h.trans h')
              · exact Or.inr (Or.inl (h.trans h'))
            · rcases max_choice (2 * La - Ud) (Ld + 2 * Lb) with h' | h'
              · exact Or.inr (Or.inr (Or.inl (h.trans h')))
              · exact Or.inr (Or.inr (Or.inr (h.trans h')))
          rcases h_choice with h | h | h | h <;> omega
        have hSlo_lt : Slo + 1 ≤ Shi := by
          refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> omega
        have h1' := hlo_hi (Slo + 1) (by omega) hSlo_lt
        set lo1 : ℤ := max (max Ld (2 * La - (Slo + 1))) ((Slo + 1) - 2 * Ub) with hlo1_def
        have hpar1 : (lo1 - (Slo + 1)) % 2 = 0 := by
          rcases max_choice (max Ld (2 * La - (Slo + 1))) ((Slo + 1) - 2 * Ub) with h | h
          · rcases max_choice Ld (2 * La - (Slo + 1)) with h' | h'
            · have := (hlo1_def.trans h).trans h'; omega
            · have := (hlo1_def.trans h).trans h'; omega
          · have := hlo1_def.trans h; omega
        exact ⟨Slo + 1, lo1, by omega, hSlo_lt, le_rfl, h1', hpar1⟩
  obtain ⟨s, d, hs1, hs2, hd1, hd2, hpar⟩ := hstep
  have hsL1 : L1 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs1
  have hsU1 : s ≤ U1 := le_trans hs2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd_ge1 : Ld ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd1
  have hd_ge2 : 2 * La - s ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd1
  have hd_ge3 : s - 2 * Ub ≤ d := le_trans (le_max_right _ _) hd1
  have hd_le1 : d ≤ Ud := le_trans hd2 (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd_le2 : d ≤ 2 * Ua - s := le_trans hd2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd_le3 : d ≤ s - 2 * Lb := le_trans hd2 (min_le_right _ _)
  refine ⟨(s + d) / 2, (s - d) / 2, ?_⟩
  omega

private theorem exists_int_octahedral
    (La Ua Lb Ub Lz Uz L1 U1 L2 U2 L3 U3 : ℤ)
    (h1 : La ≤ Ua) (h2 : Lb ≤ Ub) (h3 : Lz ≤ Uz)
    (h4 : L1 ≤ U1) (h5 : L2 ≤ U2) (h6 : L3 ≤ U3)
    (h7 : L1 ≤ Ua + Ub) (h8 : La + Lb ≤ U1)
    (h9 : L2 ≤ Ua + Uz) (h10 : La + Lz ≤ U2)
    (h11 : L3 ≤ Ub + Uz) (h12 : Lb + Lz ≤ U3)
    (h13 : L1 + Lz ≤ Ua + U3) (h14 : L1 + Lz ≤ Ub + U2)
    (h15 : L2 + Lb ≤ Ua + U3) (h16 : L2 + Lb ≤ Uz + U1)
    (h17 : L3 + La ≤ Ub + U2) (h18 : L3 + La ≤ Uz + U1)
    (h19 : L1 + L2 ≤ 2 * Ua + U3) (h20 : 2 * La + L3 ≤ U1 + U2)
    (h21 : L1 + L3 ≤ 2 * Ub + U2) (h22 : 2 * Lb + L2 ≤ U1 + U3)
    (h23 : L2 + L3 ≤ 2 * Uz + U1) (h24 : 2 * Lz + L1 ≤ U2 + U3)
    (h25 : L1 + L2 + L3 + 1 ≤ U1 + U2 + U3) :
    ∃ a b z : ℤ,
      La ≤ a ∧ a ≤ Ua ∧ Lb ≤ b ∧ b ≤ Ub ∧ Lz ≤ z ∧ z ≤ Uz ∧
      L1 ≤ a + b ∧ a + b ≤ U1 ∧ L2 ≤ a + z ∧ a + z ≤ U2 ∧ L3 ≤ b + z ∧ b + z ≤ U3 := by
  have ⟨a, b, ha1, ha2, hb1, hb2, hab1, hab2, hd1, hd2⟩ :=
    exists_int_octagon_2d (max La (L2 - Uz)) (min Ua (U2 - Lz))
      (max Lb (L3 - Uz)) (min Ub (U3 - Lz)) L1 U1 (L2 - U3) (U2 - L3)
      (max_le (le_min h1 (by omega)) (le_min (by omega) (by omega)))
      (max_le (le_min h2 (by omega)) (le_min (by omega) (by omega)))
      h4 (by omega)
      (by rcases min_choice Ua (U2 - Lz) with h | h <;> rcases min_choice Ub (U3 - Lz) with h' | h' <;> rw [h, h'] <;> omega)
      (by rcases max_choice La (L2 - Uz) with h | h <;> rcases max_choice Lb (L3 - Uz) with h' | h' <;> rw [h, h'] <;> omega)
      (by rcases min_choice Ua (U2 - Lz) with h | h <;> rcases max_choice Lb (L3 - Uz) with h' | h' <;> rw [h, h'] <;> omega)
      (by rcases max_choice La (L2 - Uz) with h | h <;> rcases min_choice Ub (U3 - Lz) with h' | h' <;> rw [h, h'] <;> omega)
      (by rcases min_choice Ua (U2 - Lz) with h | h <;> rw [h] <;> omega)
      (by rcases max_choice La (L2 - Uz) with h | h <;> rw [h] <;> omega)
      (by rcases min_choice Ub (U3 - Lz) with h | h <;> rw [h] <;> omega)
      (by rcases max_choice Lb (L3 - Uz) with h | h <;> rw [h] <;> omega)
      (by omega)
  have ha_lo1 : La ≤ a := le_trans (le_max_left _ _) ha1
  have ha_lo2 : L2 - Uz ≤ a := le_trans (le_max_right _ _) ha1
  have ha_hi1 : a ≤ Ua := le_trans ha2 (min_le_left _ _)
  have ha_hi2 : a ≤ U2 - Lz := le_trans ha2 (min_le_right _ _)
  have hb_lo1 : Lb ≤ b := le_trans (le_max_left _ _) hb1
  have hb_lo2 : L3 - Uz ≤ b := le_trans (le_max_right _ _) hb1
  have hb_hi1 : b ≤ Ub := le_trans hb2 (min_le_left _ _)
  have hb_hi2 : b ≤ U3 - Lz := le_trans hb2 (min_le_right _ _)
  refine ⟨a, b, max Lz (max (L2 - a) (L3 - b)), ?_⟩
  have hz1 : Lz ≤ max Lz (max (L2 - a) (L3 - b)) := le_max_left _ _
  have hz2 : L2 - a ≤ max Lz (max (L2 - a) (L3 - b)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hz3 : L3 - b ≤ max Lz (max (L2 - a) (L3 - b)) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hz4 : max Lz (max (L2 - a) (L3 - b)) ≤ Uz := max_le h3 (max_le (by omega) (by omega))
  have hz5 : max Lz (max (L2 - a) (L3 - b)) ≤ U2 - a := max_le (by omega) (max_le (by omega) (by omega))
  have hz6 : max Lz (max (L2 - a) (L3 - b)) ≤ U3 - b := max_le (by omega) (max_le (by omega) (by omega))
  exact ⟨ha_lo1, ha_hi1, hb_lo1, hb_hi1, hz1, hz4, hab1, hab2, by omega, by omega, by omega, by omega⟩

/- ### 5. Wide 4-step algebraic octahedral core and exact theorem -/

private theorem zadd {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := add_nonneg ha hb
private theorem zmul {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private theorem zpow {a : ℤ} {n : ℕ} (ha : 0 ≤ a) : 0 ≤ a ^ n := pow_nonneg ha n
private theorem zposR {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := add_pos_of_nonneg_of_pos ha hb
private theorem zaddP {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := add_pos ha hb
private theorem zmulP {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := mul_pos ha hb
private theorem zpowP {a : ℤ} {n : ℕ} (ha : 0 < a) : 0 < a ^ n := pow_pos ha n
private theorem znat {n : ℕ} : (0 : ℤ) ≤ (OfNat.ofNat n : ℤ) := Int.natCast_nonneg n
private theorem znatP {n : ℕ} [NeZero n] : (0 : ℤ) < (OfNat.ofNat n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)

private theorem le1 {a b : ℤ} (R : ℤ) (heq : b - a = R)
    (hR : 0 ≤ R := by with_reducible repeat first | assumption | apply zadd | apply zmul | apply zpow | exact le_rfl | exact znat) :
    a ≤ b := by omega

private theorem leM {a b : ℤ} (D R : ℤ) (heq : D * (b - a) = R)
    (hD : 0 < D := by with_reducible repeat first | assumption | apply zaddP | apply zmulP | apply zpowP | exact znatP)
    (hR : 0 ≤ R := by with_reducible repeat first | assumption | apply zadd | apply zmul | apply zpow | exact le_rfl | exact znat) :
    a ≤ b := by
  have h1 : 0 ≤ D * (b - a) := heq ▸ hR
  have h2 : 0 ≤ b - a := (mul_nonneg_iff_of_pos_left hD).mp h1
  omega

private theorem lt1 {a b : ℤ} (R : ℤ) (heq : b - a = R)
    (hR : 0 < R := by with_reducible repeat first | assumption | apply zposR | apply zadd | apply zmul | apply zpow | apply zmulP | apply zpowP | exact znat | exact znatP) :
    a + 1 ≤ b := by omega

private theorem ltM {a b : ℤ} (D R : ℤ) (heq : D * (b - a) = R)
    (hD : 0 < D := by with_reducible repeat first | assumption | apply zaddP | apply zmulP | apply zpowP | exact znatP)
    (hR : 0 < R := by with_reducible repeat first | assumption | apply zposR | apply zadd | apply zmul | apply zpow | apply zmulP | apply zpowP | exact znat | exact znatP) :
    a + 1 ≤ b := by
  have h1 : 0 < D * (b - a) := heq ▸ hR
  have h2 : 0 < b - a := (mul_pos_iff_of_pos_left hD).mp h1
  omega

private theorem nonneg_eq {E : ℤ} (R : ℤ) (h : E = R)
    (hR : 0 ≤ R := by with_reducible repeat first | assumption | apply zadd | apply zmul | apply zpow | exact le_rfl | exact znat) :
    0 ≤ E := h ▸ hR

private theorem nonneg_of_eq {R E : ℤ} (hR : 0 ≤ R) (h : R = E) : 0 ≤ E := h ▸ hR

private theorem max3_le {a b c u : ℤ} (h1 : a ≤ u) (h2 : b ≤ u) (h3 : c ≤ u) :
    max a (max b c) ≤ u := max_le h1 (max_le h2 h3)

private theorem max5_le {a b c d e u : ℤ}
    (h1 : a ≤ u) (h2 : b ≤ u) (h3 : c ≤ u) (h4 : d ≤ u) (h5 : e ≤ u) :
    max a (max b (max c (max d e))) ≤ u :=
  max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))

private theorem max3_add_max3_le {a1 a2 a3 b1 b2 b3 u : ℤ}
    (h11 : a1 + b1 ≤ u) (h12 : a1 + b2 ≤ u) (h13 : a1 + b3 ≤ u)
    (h21 : a2 + b1 ≤ u) (h22 : a2 + b2 ≤ u) (h23 : a2 + b3 ≤ u)
    (h31 : a3 + b1 ≤ u) (h32 : a3 + b2 ≤ u) (h33 : a3 + b3 ≤ u) :
    max a1 (max a2 a3) + max b1 (max b2 b3) ≤ u := by
  have hb (a : ℤ) (x1 : a + b1 ≤ u) (x2 : a + b2 ≤ u) (x3 : a + b3 ≤ u) :
      a + max b1 (max b2 b3) ≤ u := by
    have : max b1 (max b2 b3) ≤ u - a := max3_le (by omega) (by omega) (by omega)
    omega
  have ha : max a1 (max a2 a3) ≤ u - max b1 (max b2 b3) :=
    max3_le (by have := hb a1 h11 h12 h13; omega)
            (by have := hb a2 h21 h22 h23; omega)
            (by have := hb a3 h31 h32 h33; omega)
  omega

private theorem max3_add_max5_le {a1 a2 a3 b1 b2 b3 b4 b5 u : ℤ}
    (h11 : a1 + b1 ≤ u) (h12 : a1 + b2 ≤ u) (h13 : a1 + b3 ≤ u) (h14 : a1 + b4 ≤ u) (h15 : a1 + b5 ≤ u)
    (h21 : a2 + b1 ≤ u) (h22 : a2 + b2 ≤ u) (h23 : a2 + b3 ≤ u) (h24 : a2 + b4 ≤ u) (h25 : a2 + b5 ≤ u)
    (h31 : a3 + b1 ≤ u) (h32 : a3 + b2 ≤ u) (h33 : a3 + b3 ≤ u) (h34 : a3 + b4 ≤ u) (h35 : a3 + b5 ≤ u) :
    max a1 (max a2 a3) + max b1 (max b2 (max b3 (max b4 b5))) ≤ u := by
  have hb (a : ℤ) (x1 : a + b1 ≤ u) (x2 : a + b2 ≤ u) (x3 : a + b3 ≤ u)
      (x4 : a + b4 ≤ u) (x5 : a + b5 ≤ u) :
      a + max b1 (max b2 (max b3 (max b4 b5))) ≤ u := by
    have : max b1 (max b2 (max b3 (max b4 b5))) ≤ u - a :=
      max5_le (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have ha : max a1 (max a2 a3) ≤ u - max b1 (max b2 (max b3 (max b4 b5))) :=
    max3_le (by have := hb a1 h11 h12 h13 h14 h15; omega)
            (by have := hb a2 h21 h22 h23 h24 h25; omega)
            (by have := hb a3 h31 h32 h33 h34 h35; omega)
  omega

private theorem two_mul_max3_add_max3_le {a1 a2 a3 b1 b2 b3 u : ℤ}
    (h11 : 2 * a1 + b1 ≤ u) (h12 : 2 * a1 + b2 ≤ u) (h13 : 2 * a1 + b3 ≤ u)
    (h21 : 2 * a2 + b1 ≤ u) (h22 : 2 * a2 + b2 ≤ u) (h23 : 2 * a2 + b3 ≤ u)
    (h31 : 2 * a3 + b1 ≤ u) (h32 : 2 * a3 + b2 ≤ u) (h33 : 2 * a3 + b3 ≤ u) :
    2 * max a1 (max a2 a3) + max b1 (max b2 b3) ≤ u := by
  have hb (a : ℤ) (x1 : 2 * a + b1 ≤ u) (x2 : 2 * a + b2 ≤ u) (x3 : 2 * a + b3 ≤ u) :
      2 * a + max b1 (max b2 b3) ≤ u := by
    have : max b1 (max b2 b3) ≤ u - 2 * a := max3_le (by omega) (by omega) (by omega)
    omega
  have h1 := hb a1 h11 h12 h13; have h2 := hb a2 h21 h22 h23; have h3 := hb a3 h31 h32 h33
  rcases max_choice a1 (max a2 a3) with h | h
  · rw [h]; exact h1
  · rw [h]; rcases max_choice a2 a3 with h' | h' <;> rw [h'] <;> assumption

private theorem two_mul_max5_add_max3_le {a1 a2 a3 a4 a5 b1 b2 b3 u : ℤ}
    (h11 : 2 * a1 + b1 ≤ u) (h12 : 2 * a1 + b2 ≤ u) (h13 : 2 * a1 + b3 ≤ u)
    (h21 : 2 * a2 + b1 ≤ u) (h22 : 2 * a2 + b2 ≤ u) (h23 : 2 * a2 + b3 ≤ u)
    (h31 : 2 * a3 + b1 ≤ u) (h32 : 2 * a3 + b2 ≤ u) (h33 : 2 * a3 + b3 ≤ u)
    (h41 : 2 * a4 + b1 ≤ u) (h42 : 2 * a4 + b2 ≤ u) (h43 : 2 * a4 + b3 ≤ u)
    (h51 : 2 * a5 + b1 ≤ u) (h52 : 2 * a5 + b2 ≤ u) (h53 : 2 * a5 + b3 ≤ u) :
    2 * max a1 (max a2 (max a3 (max a4 a5))) + max b1 (max b2 b3) ≤ u := by
  have hb (a : ℤ) (x1 : 2 * a + b1 ≤ u) (x2 : 2 * a + b2 ≤ u) (x3 : 2 * a + b3 ≤ u) :
      2 * a + max b1 (max b2 b3) ≤ u := by
    have : max b1 (max b2 b3) ≤ u - 2 * a := max3_le (by omega) (by omega) (by omega)
    omega
  have h1 := hb a1 h11 h12 h13; have h2 := hb a2 h21 h22 h23
  have h3 := hb a3 h31 h32 h33; have h4 := hb a4 h41 h42 h43; have h5 := hb a5 h51 h52 h53
  rcases max_choice a1 (max a2 (max a3 (max a4 a5))) with h | h
  · rw [h]; exact h1
  · rw [h]; rcases max_choice a2 (max a3 (max a4 a5)) with h' | h'
    · rw [h']; exact h2
    · rw [h']; rcases max_choice a3 (max a4 a5) with h'' | h''
      · rw [h'']; exact h3
      · rw [h'']; rcases max_choice a4 a5 with h''' | h''' <;> rw [h'''] <;> assumption

private theorem max3_add_max3_add_max3_add_one_le {a1 a2 a3 b1 b2 b3 c1 c2 c3 u : ℤ}
    (h111 : a1 + b1 + c1 + 1 ≤ u) (h112 : a1 + b1 + c2 + 1 ≤ u) (h113 : a1 + b1 + c3 + 1 ≤ u)
    (h121 : a1 + b2 + c1 + 1 ≤ u) (h122 : a1 + b2 + c2 + 1 ≤ u) (h123 : a1 + b2 + c3 + 1 ≤ u)
    (h131 : a1 + b3 + c1 + 1 ≤ u) (h132 : a1 + b3 + c2 + 1 ≤ u) (h133 : a1 + b3 + c3 + 1 ≤ u)
    (h211 : a2 + b1 + c1 + 1 ≤ u) (h212 : a2 + b1 + c2 + 1 ≤ u) (h213 : a2 + b1 + c3 + 1 ≤ u)
    (h221 : a2 + b2 + c1 + 1 ≤ u) (h222 : a2 + b2 + c2 + 1 ≤ u) (h223 : a2 + b2 + c3 + 1 ≤ u)
    (h231 : a2 + b3 + c1 + 1 ≤ u) (h232 : a2 + b3 + c2 + 1 ≤ u) (h233 : a2 + b3 + c3 + 1 ≤ u)
    (h311 : a3 + b1 + c1 + 1 ≤ u) (h312 : a3 + b1 + c2 + 1 ≤ u) (h313 : a3 + b1 + c3 + 1 ≤ u)
    (h321 : a3 + b2 + c1 + 1 ≤ u) (h322 : a3 + b2 + c2 + 1 ≤ u) (h323 : a3 + b2 + c3 + 1 ≤ u)
    (h331 : a3 + b3 + c1 + 1 ≤ u) (h332 : a3 + b3 + c2 + 1 ≤ u) (h333 : a3 + b3 + c3 + 1 ≤ u) :
    max a1 (max a2 a3) + max b1 (max b2 b3) + max c1 (max c2 c3) + 1 ≤ u := by
  have hbc (a : ℤ)
      (x11 : a + b1 + c1 + 1 ≤ u) (x12 : a + b1 + c2 + 1 ≤ u) (x13 : a + b1 + c3 + 1 ≤ u)
      (x21 : a + b2 + c1 + 1 ≤ u) (x22 : a + b2 + c2 + 1 ≤ u) (x23 : a + b2 + c3 + 1 ≤ u)
      (x31 : a + b3 + c1 + 1 ≤ u) (x32 : a + b3 + c2 + 1 ≤ u) (x33 : a + b3 + c3 + 1 ≤ u) :
      a + max b1 (max b2 b3) + max c1 (max c2 c3) + 1 ≤ u := by
    have : max b1 (max b2 b3) + max c1 (max c2 c3) ≤ u - a - 1 :=
      max3_add_max3_le (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    omega
  have ha : max a1 (max a2 a3) ≤ u - max b1 (max b2 b3) - max c1 (max c2 c3) - 1 :=
    max3_le
      (by have := hbc a1 h111 h112 h113 h121 h122 h123 h131 h132 h133; omega)
      (by have := hbc a2 h211 h212 h213 h221 h222 h223 h231 h232 h233; omega)
      (by have := hbc a3 h311 h312 h313 h321 h322 h323 h331 h332 h333; omega)
  omega

private theorem wide4_extra_cuts
    (r0 r1 r2 r3 w0 w1 w2 w3 : ℤ)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hL2 : 0 ≤ w2+w3-r2-r3)
    (hW101 : 0 ≤ (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3)) (hW102 : 0 ≤ (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3)) (hW103 : 0 ≤ (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW202 : 0 ≤ (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3)) (hW212 : 0 ≤ (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3)) :
    (0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)) ∧ (0 ≤ r0*w0+w2*(w1+w2+w3-r1-r2-r0)) ∧
    (0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0)) ∧ (0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0)) ∧
    (0 ≤ r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0)) ∧ (0 ≤ r1*w1+w2*(w2+w3-r1-r2)) ∧ (0 ≤ w2*(w2+w3-r2)) := by
  let e1 : ℤ := w1+w2+w3-r0-r1; let e2 : ℤ := w1+w2+w3-r0-r1-r2; let e3 : ℤ := w1+w2+w3-r0-r1-r2-r3
  have h101 : 0 ≤ r0*w0+w1*e1+w2*e2+w3*e3 :=
    nonneg_of_eq hW101 (by dsimp only [e1, e2, e3]; ring)
  have h102 : 0 ≤ r0*w0+w2*e2+w3*e3 :=
    nonneg_of_eq hW102 (by dsimp only [e2, e3]; ring)
  have h103 : 0 ≤ r0*w0+w3*e3 :=
    nonneg_of_eq hW103 (by dsimp only [e3]; ring)
  have hC1 : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0) := by
    by_cases h : 0 ≤ e1
    · have : 0 ≤ w1*e1 := mul_nonneg (le_of_lt hw1) h
      have : 0 ≤ r0*w0 := mul_nonneg (le_of_lt hr0) (le_of_lt hw0)
      have : r0*w0+w1*(w1+w2+w3-r1-r0) = r0*w0+w1*e1 := by dsimp only [e1]; ring
      linarith
    · have : w2*e2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw2) (by dsimp only [e1,e2] at h ⊢; omega)
      have : w3*e3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw3) (by dsimp only [e1,e3] at h ⊢; omega)
      have : r0*w0+w1*(w1+w2+w3-r1-r0) = r0*w0+w1*e1 := by dsimp only [e1]; ring
      linarith
  have hC2 : 0 ≤ r0*w0+w2*(w1+w2+w3-r1-r2-r0) := by
    by_cases h : 0 ≤ e2
    · have : 0 ≤ w2*e2 := mul_nonneg (le_of_lt hw2) h
      have : 0 ≤ r0*w0 := mul_nonneg (le_of_lt hr0) (le_of_lt hw0)
      have : r0*w0+w2*(w1+w2+w3-r1-r2-r0) = r0*w0+w2*e2 := by dsimp only [e2]; ring
      linarith
    · have : w3*e3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw3) (by dsimp only [e2,e3] at h ⊢; omega)
      have : r0*w0+w2*(w1+w2+w3-r1-r2-r0) = r0*w0+w2*e2 := by dsimp only [e2]; ring
      linarith
  have hC12 : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0) := by
    by_cases h : 0 ≤ e3
    · have : 0 ≤ w1*e1 := mul_nonneg (le_of_lt hw1) (by dsimp only [e1,e3] at h ⊢; omega)
      have : 0 ≤ w2*e2 := mul_nonneg (le_of_lt hw2) (by dsimp only [e2,e3] at h ⊢; omega)
      have : 0 ≤ r0*w0 := mul_nonneg (le_of_lt hr0) (le_of_lt hw0)
      have : r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0) = r0*w0+w1*e1+w2*e2 := by dsimp only [e1,e2]; ring
      linarith
    · have : w3*e3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw3) (by omega)
      have : r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0) = r0*w0+w1*e1+w2*e2 := by dsimp only [e1,e2]; ring
      linarith
  have hC13 : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0) := by
    by_cases h : 0 ≤ e2
    · have : 0 ≤ w1*e1 := mul_nonneg (le_of_lt hw1) (by dsimp only [e1,e2] at h ⊢; omega)
      have : r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0) = (r0*w0+w3*e3)+w1*e1 := by dsimp only [e1,e3]; ring
      linarith
    · have : w2*e2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw2) (by omega)
      have : r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0) = r0*w0+w1*e1+w3*e3 := by dsimp only [e1,e3]; ring
      linarith
  have hD02 : 0 ≤ r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0) := by
    by_cases h : 0 ≤ w2+w3-r1-r2-r0
    · have : 0 ≤ w2*(w2+w3-r1-r2-r0) := mul_nonneg (le_of_lt hw2) h
      have : 0 ≤ r0*(w0+w1)+r1*w1 := add_nonneg (mul_nonneg (le_of_lt hr0) (by omega)) (mul_nonneg (le_of_lt hr1) (le_of_lt hw1))
      linarith
    · have : w3*(w2+w3-r0-r1-r2-r3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw3) (by omega)
      have : r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0)+w3*(w2+w3-r0-r1-r2-r3) = (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3) := by ring
      linarith
  have hD12 : 0 ≤ r1*w1+w2*(w2+w3-r1-r2) := by
    by_cases h : 0 ≤ w2+w3-r1-r2
    · have : 0 ≤ w2*(w2+w3-r1-r2) := mul_nonneg (le_of_lt hw2) h
      have : 0 ≤ r1*w1 := mul_nonneg (le_of_lt hr1) (le_of_lt hw1)
      linarith
    · have : w3*(w2+w3-r1-r2-r3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hw3) (by omega)
      have : r1*w1+w2*(w2+w3-r1-r2)+w3*(w2+w3-r1-r2-r3) = (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3) := by ring
      linarith
  exact ⟨hC1, hC2, hC12, hC13, hD02, hD12, mul_nonneg (le_of_lt hw2) (by omega)⟩

section Wide4Octa
variable (r0 r1 r2 r3 w0 w1 w2 w3 : ℤ)
  (hr0 : 0 < r0) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
  (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
  (hL0_ : 0 ≤ w0+w1+w2+w3-r0-r1-r2-r3)
  (hL1_ : 0 ≤ w1+w2+w3-r1-r2-r3)
  (hL2_ : 0 ≤ w2+w3-r2-r3)
  (hL3_ : 0 ≤ w3-r3)
  (hW002_ : 0 ≤ (w0+w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w0+w1+w2+w3)*r0+r1*(w1+w2+w3)+r2*(w2+w3)+r3*w3))
  (hW101_ : 0 ≤ (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW102_ : 0 ≤ (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW103_ : 0 ≤ (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW111_ : 0 ≤ (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW112_ : 0 ≤ (w1+w2+w3)*(r0+(w2+w3))+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW113_ : 0 ≤ (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW122_ : 0 ≤ (w1+w2+w3)*((r0+r1)+(w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW123_ : 0 ≤ (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW202_ : 0 ≤ (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3))
  (hW203_ : 0 ≤ (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3))
  (hW212_ : 0 ≤ (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3))
  (hW213_ : 0 ≤ (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3))
  (hW222_ : 0 ≤ (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3))
  (hW223_ : 0 ≤ (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3))
  (hW233_ : 0 ≤ (w2+w3)*((r0+r1+r2)+w3)-((w2+w3)*(r0+r1+r2)+r3*w3))
  (hW303_ : 0 ≤ w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)))
  (hW313_ : 0 ≤ w3*(r0+w3)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)))
  (hW323_ : 0 ≤ w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)))
  (hW333_ : 0 ≤ w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)))
  (hC1_ : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0))
  (hC2_ : 0 ≤ r0*w0+w2*(w1+w2+w3-r1-r2-r0))
  (hC12_ : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0))
  (hC13_ : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0))
  (hD02_ : 0 ≤ r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0))
  (hD12_ : 0 ≤ r1*w1+w2*(w2+w3-r1-r2))
  (hD22_ : 0 ≤ w2*(w2+w3-r2))

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW101_ hW103_ hW202_ hW203_ hW223_ hC1_ hC2_ hD02_ hD22_ in
private theorem w4_sh_noUx1 :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (Lz ≤ (w2*w3)) ∧ (L1b ≤ (r1*w1)) ∧ (La + Lb ≤ (r1*w1)) := by
  intro M a1 a2 b1 b2 z1 z2 z3 z4 p1 p2 p3 La Lb Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine ⟨?_, ?_, ?_⟩
  ·
    refine max5_le ?_ ?_ ?_ ?_ ?_
    · exact le1 (w2*w3) (by ring)
    · exact le1 (D22) (by dsimp only [D22,z1];ring)
    · exact le1 (W223) (by dsimp only [W223,z2];ring)
    · exact le1 (W103+r0*w2) (by dsimp only [M,W103,z3];ring)
    · exact le1 (C2+r0*w3) (by dsimp only [C2,M,z4];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (w1^2) (by dsimp only [p1];ring)
    · exact leM (w0+w1+w2+w3) (w1*w1*L0+r0*w0^2+2*r0*w0*w2+2*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+r2*w1^2+r3*w1^2) (by dsimp only [L0,M,p2];ring)
    · exact le1 (W202) (by dsimp only [M,W202,p3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (r1*w1) (by ring)
    · exact le1 (W203) (by dsimp only [M,W203,b1];ring)
    · exact leM (w0+w1+w3) (w1*w1*L0+r0*w0^2+2*r0*w0*w3+r0*w3^2+r1*w1^2+r2*w1^2+r3*w1^2+w0*w1*w2+w1*w2*w3) (by dsimp only [L0,M,b2];ring)
    · exact le1 (D02) (by dsimp only [D02,M,a1];ring)
    · exact le1 (W202+r0*w0+r0*w1) (by dsimp only [M,W202,a1,b1];ring)
    · exact le1 (C2+r0*w0+r0*w3+w1^2) (by dsimp only [C2,M,a1,b2];ring)
    · exact leM (w0+w1+w2) (w1*w1*L0+r0*w0^2+2*r0*w0*w2+r0*w2^2+r1*w1^2+r2*w1^2+r3*w1^2+w0*w1*w3+w1*w2*w3) (by dsimp only [L0,M,a2];ring)
    · exact le1 (W103+r0*w0+r0*w2+w1^2) (by dsimp only [M,W103,a2,b1];ring)
    · exact leM (w1+w2+w3) (w1*W101+w1*C1+2*r0*w0*w2+2*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+r2*w1*w2+r2*w1*w3+r3*w1*w3) (by dsimp only [C1,M,W101,a2,b2];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW101_ hW103_ hW112_ hW113_ hW202_ hW203_ hW212_ hW213_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_ in
private theorem w4_sh_noUx2 :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b + Lb ≤ (w2*w3) + (r1*w1)) ∧ (L3b + La ≤ (w2*w3) + (r1*w1)) ∧ (L2b + L3b ≤ 2*(w2*w3) + (r1*w1)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W112 : ℤ := (w1+w2+w3)*(r0+(w2+w3))+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW112 : 0 ≤ W112 := hW112_; clear hW112_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W212 : ℤ := (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW212 : 0 ≤ W212 := hW212_; clear hW212_
  let W213 : ℤ := (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW213 : 0 ≤ W213 := hW213_; clear hW213_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D12 : ℤ := r1*w1+w2*(w2+w3-r1-r2); have hD12 : 0 ≤ D12 := hD12_; clear hD12_
  refine ⟨?_, ?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (D12) (by dsimp only [D12,q1];ring)
    · exact le1 (W202+r0*w2) (by dsimp only [M,W202,b1,q1];ring)
    · exact leM (w1+w2+w3) (w2*W112+w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w1^2+r3*w2*w3) (by dsimp only [C12,M,W112,b2,q1];ring)
    · exact le1 (D02+r0*w3) (by dsimp only [D02,M,q2];ring)
    · exact le1 (W202+r0*w0+r0*w1+r0*w3) (by dsimp only [M,W202,b1,q2];ring)
    · exact le1 (C2+r0*w0+2*r0*w3+w1^2) (by dsimp only [C2,M,b2,q2];ring)
    · exact leM (w1+w2) (w2*W103+w1*C13+r0*w2^2+r1*w1^2+w1*w2*w3) (by dsimp only [C13,M,W103,q3];ring)
    · exact le1 (2*W103+r0*w2+w1^2) (by dsimp only [M,W103,b1,q3];ring)
    · exact leM (w0+w1+w2+w3) (w1*W101+w2*W103+w0*C13+w3*C13+w1*w1*L0+r0*w0^2+2*r0*w0*w2+2*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+r2*w1^2+r2*w1*w2+r3*w1^2) (by dsimp only [C13,L0,M,W101,W103,b2,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W213) (by dsimp only [W213,s1];ring)
    · exact le1 (W202+r0*w3) (by dsimp only [M,W202,a1,s1];ring)
    · exact leM (w1+w2+w3) (w2*W103+w3*W103+w1*C13+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2) (by dsimp only [C13,M,W103,a2,s1];ring)
    · exact le1 (W203+r0*w2) (by dsimp only [M,W203,s2];ring)
    · exact le1 (W202+r0*w0+r0*w1+r0*w2) (by dsimp only [M,W202,a1,s2];ring)
    · exact le1 (W103+r0*w0+2*r0*w2+w1^2) (by dsimp only [M,W103,a2,s2];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w1^2+r1*w1*w2+r3*w2*w3) (by dsimp only [C12,M,W101,s3];ring)
    · exact le1 (2*C2+r0*w3+w1^2) (by dsimp only [C2,M,a1,s3];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*W101+w1*C1+r0*w0*w2+2*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+r2*w1*w3+r3*w1*w3+r3*w2*w3) (by dsimp only [C1,M,W101,a2,s3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W212) (by dsimp only [W212,q1,s1];ring)
    · exact le1 (W202+2*r0*w2) (by dsimp only [M,W202,q1,s2];ring)
    · exact leM (w1+w2+w3) (w2*W101+w2*W212+w1*C12+w1*D12+r0*w0*w3+r0*w2*w3+r0*w3^2+2*r3*w2*w3) (by dsimp only [C12,D12,M,W101,W212,q1,s3];ring)
    · exact le1 (W202+2*r0*w3) (by dsimp only [M,W202,q2,s1];ring)
    · exact le1 (W212+2*r0*w0+2*r0*w1) (by dsimp only [M,W212,q2,s2];ring)
    · exact le1 (2*C2+2*r0*w3+w1^2) (by dsimp only [C2,M,q2,s3];ring)
    · exact leM (w1+w2) (w2*W103+w2*W113+w1*W213+w1*C13+r0*w2^2) (by dsimp only [C13,M,W103,W113,W213,q3,s1];ring)
    · exact le1 (2*W103+2*r0*w2+w1^2) (by dsimp only [M,W103,q3,s2];ring)
    · exact le1 (W212+2*C1) (by dsimp only [C1,M,W212,q3,s3];ring)

include hr0 hr2 hr3 hw1 hw2 hw3 hL1_ hW102_ hW103_ hW113_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_b1_noUx :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (La ≤ (w1*w2)) ∧ (Lb ≤ (w1*w3)) ∧ (L1b ≤ (w1*w2) + (w1*w3)) ∧ (L2b ≤ (w1*w2) + (w2*w3)) ∧ (L3b ≤ (w1*w3) + (w2*w3)) := by
  intro M a1 a2 b1 b2 p1 p2 p3 q1 q2 q3 s1 s2 s3 La Lb L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (w1*w2) (by ring)
    · exact le1 (C2+r0*w1) (by dsimp only [C2,M,a1];ring)
    · exact le1 (C1+r0*w2) (by dsimp only [C1,M,a2];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (w1*w3) (by ring)
    · exact le1 (W103+r0*w1) (by dsimp only [M,W103,b1];ring)
    · exact le1 (C1+r0*w3) (by dsimp only [C1,M,b2];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (w1*L1+r2*w1+r3*w1) (by dsimp only [L1,p1];ring)
    · exact le1 (C1+r0*w2+r0*w3) (by dsimp only [C1,M,p2];ring)
    · exact le1 (W102+r0*w1) (by dsimp only [M,W102,p3];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (w2*L1+r3*w2) (by dsimp only [L1,q1];ring)
    · exact le1 (C2+r0*w1+r0*w3) (by dsimp only [C2,M,q2];ring)
    · exact le1 (C13+r0*w2) (by dsimp only [C13,M,q3];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (W113) (by dsimp only [W113,s1];ring)
    · exact le1 (W103+r0*w1+r0*w2) (by dsimp only [M,W103,s2];ring)
    · exact le1 (C12+r0*w3) (by dsimp only [C12,M,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW123_ hW202_ hW203_ hW222_ hW223_ hC1_ hC12_ hC13_ hD02_ hD22_ in
private theorem w4_b2_noUx (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (La ≤ (r1*w2)) ∧ (Lb ≤ (r1*w3)) ∧ (L1b ≤ (r1*w2) + (r1*w3)) ∧ (L2b ≤ (r1*w2) + (w2*w3)) ∧ (L3b ≤ (r1*w3) + (w2*w3)) := by
  intro M a1 a2 b1 b2 p1 p2 p3 q1 q2 q3 s1 s2 s3 La Lb L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W123 : ℤ := (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW123 : 0 ≤ W123 := hW123_; clear hW123_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (r1*w2) (by ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (D22+r0*sp+r0*w0) (by dsimp only [D22,M,a1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (D02+r1*sp) (by dsimp only [D02,M,a1,sp];ring)
    · exact leM (w1+w2+w3) (w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3) (by dsimp only [C13,M,a2];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (r1*w3) (by ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W223+r0*sp+r0*w0) (by dsimp only [M,W223,b1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W203+r1*sp) (by dsimp only [M,W203,b1,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2) (by dsimp only [C12,M,b2];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (w1*R1+r1*w2+r1*w3) (by dsimp only [R1,p1];ring)
    · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,p2];ring)
    · by_cases hs : 0 ≤ w2 + w3 - w1
      · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
        exact le1 (W202+r1*sp) (by dsimp only [M,W202,p3,sp];ring)
      · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
        exact le1 (W222+r0*sp+r0*w0) (by dsimp only [M,W222,p3,sp];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (D22) (by dsimp only [D22,q1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (D22+r0*sp+r0*w0+r0*w3) (by dsimp only [D22,M,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (D02+r1*sp+r0*w3) (by dsimp only [D02,M,q2,sp];ring)
    · exact leM (w1+w2+w3) (w2*W123+w1*C13+w3*C13+r0*w0*w2+r0*w2^2+r1*w2^2) (by dsimp only [C13,M,W123,q3];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (W223) (by dsimp only [W223,s1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W223+r0*sp+r0*w0+r0*w2) (by dsimp only [M,W223,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W203+r1*sp+r0*w2) (by dsimp only [M,W203,s2,sp];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW113_ hW202_ hW203_ hW213_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_ hD22_ in
private theorem w4_sh_u1_A :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b ≤ (w2*w3+r1*w2)) ∧ (L3b ≤ (w2*w3+r1*w3)) ∧ (2 * La + L3b ≤ (r1*w1) + (w2*w3+r1*w2)) ∧ (2 * Lb + L2b ≤ (r1*w1) + (w2*w3+r1*w3)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W213 : ℤ := (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW213 : 0 ≤ W213 := hW213_; clear hW213_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D12 : ℤ := r1*w1+w2*(w2+w3-r1-r2); have hD12 : 0 ≤ D12 := hD12_; clear hD12_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (D22) (by dsimp only [D22,q1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (D22+r0*sp+r0*w0+r0*w3) (by dsimp only [D22,M,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (D02+r1*sp+r0*w3) (by dsimp only [D02,M,q2,sp];ring)
    · exact leM (w1+w2) (w2*W103+w1*C13+r0*w2^2+r1*w2^2+w1*w2*w3) (by dsimp only [C13,M,W103,q3];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (W223) (by dsimp only [W223,s1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W223+r0*sp+r0*w0+r0*w2) (by dsimp only [M,W223,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W203+r1*sp+r0*w2) (by dsimp only [M,W203,s2,sp];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,s3];ring)
  ·
    refine two_mul_max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W213+r1*w2) (by dsimp only [W213,s1];ring)
    · exact le1 (W203+r0*w2+r1*w2) (by dsimp only [M,W203,s2];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w1^2+2*r1*w1*w2+r1*w2^2+r1*w2*w3+r3*w2*w3) (by dsimp only [C12,M,W101,s3];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W202+D22+r0*sp+r0*w0+r0*w3) (by dsimp only [D22,M,W202,a1,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+D02+r1*sp+r0*w3) (by dsimp only [D02,M,W202,a1,s1,sp];ring)
    · exact le1 (W202+D22+2*r0*w0+2*r0*w1) (by dsimp only [D22,M,W202,a1,s2];ring)
    · exact leM (w1+w2+w3) (2*w2*W102+w2*W202+3*w1*C2+3*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+3*r3*w2*w3+w1^3+w1^2*w3) (by dsimp only [C2,M,W102,W202,a1,s3];ring)
    · exact leM (2*w1+2*w2+3*w3) (w3*W213+2*w2*W223+4*w1*C13+2*w3*C13+4*r0*w0*w2+4*r0*w0*w3+4*r0*w2^2+6*r0*w2*w3+2*r0*w3^2+2*r1*w1^2+2*r1*w2^2+r1*w2*w3+2*r2*w1*w3+2*r3*w1*w3) (by dsimp only [C13,M,W213,W223,a2,s1];ring)
    · exact leM (2*w1+w2) (w2*W203+2*w1*C13+4*r0*w0*w1+2*r0*w0*w2+4*r0*w1*w2+3*r0*w2^2+r1*w2^2+2*w1^3+2*w1*w2*w3) (by dsimp only [C13,M,W203,a2,s2];ring)
    · exact leM (2*w1+3*w2+2*w3) (4*w1*W101+w2*W101+w2*W222+2*w1*C12+w2*D12+8*r0*w0*w2+6*r0*w0*w3+4*r0*w2^2+6*r0*w2*w3+2*r0*w3^2+2*r1*w1^2+2*r1*w2^2+r1*w2*w3+4*r2*w1*w2+4*r2*w1*w3+4*r3*w1*w3+2*r3*w2*w3) (by dsimp only [C12,D12,M,W101,W222,a2,s3];ring)
  ·
    refine two_mul_max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (D12+r1*w3) (by dsimp only [D12,q1];ring)
    · exact le1 (D02+r0*w3+r1*w3) (by dsimp only [D02,M,q2];ring)
    · exact leM (w1+w2) (w2*W103+w1*C13+r0*w2^2+r1*w1^2+r1*w1*w3+r1*w2*w3+w1*w2*w3) (by dsimp only [C13,M,W103,q3];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W202+W223+r0*sp+r0*w0+r0*w2) (by dsimp only [M,W202,W223,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+W203+r1*sp+r0*w2) (by dsimp only [M,W202,W203,b1,q1,sp];ring)
    · exact le1 (W202+W223+2*r0*w0+2*r0*w1) (by dsimp only [M,W202,W223,b1,q2];ring)
    · exact leM (w1+w2+w3) (w1*W103+2*w2*W103+2*w3*W103+w1*W203+w3*W203+w2*W223+w1*C13+r0*w0*w2+r0*w1^2+2*r0*w1*w2+r0*w2^2+r1*w3^2) (by dsimp only [C13,M,W103,W203,W223,b1,q3];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C1+w1*C12+r0*w0*w2+2*r0*w0*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C1,C12,M,W101,b2,q1];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+2*r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+3*r0*w2*w3+3*r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3+w1^3+w1^2*w2+w1^2*w3) (by dsimp only [C12,M,W101,b2,q2];ring)
    · exact leM (2*w1+2*w2+3*w3) (4*w1*W101+w2*W113+w2*W223+2*w3*W223+2*w1*C13+w3*C13+6*r0*w0*w2+8*r0*w0*w3+2*r0*w2^2+5*r0*w2*w3+4*r0*w3^2+2*r1*w1^2+r1*w1*w3+r1*w2*w3+r1*w3^2+4*r2*w1*w2+4*r2*w1*w3+4*r3*w1*w3) (by dsimp only [C13,M,W101,W113,W223,b2,q3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL2_ hW101_ hW103_ hW113_ hW202_ hW222_ hW223_ hC1_ hC2_ hC13_ hD02_ hD22_ in
private theorem w4_sh_u2_A :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    (La + Lz ≤ (w2*w3+r1*w2)) := by
  intro M a1 a2 z1 z2 z3 z4 La Lz
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (r1*w2+w2*w3) (by ring)
  · exact le1 (D22+r1*w2) (by dsimp only [D22,z1];ring)
  · exact le1 (W223+r1*w2) (by dsimp only [W223,z2];ring)
  · exact le1 (W103+r0*w2+r1*w2) (by dsimp only [M,W103,z3];ring)
  · exact le1 (C2+r0*w3+r1*w2) (by dsimp only [C2,M,z4];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (D22+r0*sp+r0*w0+w2*w3) (by dsimp only [D22,M,a1,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (D02+r1*sp+w2*w3) (by dsimp only [D02,M,a1,sp];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (2*D22+r0*sp+r0*w0) (by dsimp only [D22,M,a1,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (D02+w2*L2+r1*sp+r3*w2) (by dsimp only [D02,L2,M,a1,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W222+r0*sp+r0*w0) (by dsimp only [M,W222,a1,sp,z2];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+r0*w3+r1*w3) (by dsimp only [M,W202,a1,sp,z2];ring)
  · exact le1 (W103+D22+r0*w0+r0*w1) (by dsimp only [D22,M,W103,a1,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (C2+D22+r0*sp+r0*w0+r0*w3) (by dsimp only [C2,D22,M,a1,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (C2+D02+r1*sp+r0*w3) (by dsimp only [C2,D02,M,a1,sp,z4];ring)
  · exact leM (w1+w2+w3) (w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3+w1*w2*w3+w2^2*w3+w2*w3^2) (by dsimp only [C13,M,a2];ring)
  · exact leM (w1+2*w2+w3) (w1*W101+w2*W222+w2*D22+2*r0*w0*w2+r0*w0*w3+2*r0*w2^2+r0*w2*w3+2*r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3+r3*w2*w3+w1*w2*w3) (by dsimp only [D22,M,W101,W222,a2,z1];ring)
  · exact leM (w1+w2+w3) (w2*W223+w3*W223+w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+w1*w2*w3+w1*w3^2) (by dsimp only [C13,M,W223,a2,z2];ring)
  · exact leM (2*w1+2*w2+w3) (w2*W113+w2*W223+2*w1*C13+w3*C13+2*r0*w0*w1+4*r0*w0*w2+r0*w0*w3+2*r0*w1*w2+4*r0*w2^2+2*r1*w2^2+2*w1*w2*w3) (by dsimp only [C13,M,W113,W223,a2,z3];ring)
  · exact le1 (C1+D22+r0*w0+r0*w3) (by dsimp only [C1,D22,M,a2,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW103_ hW112_ hW202_ hW203_ hW222_ hW223_ hC1_ hC2_ hC12_ hD22_ in
private theorem w4_sh_u3_A :
    let M : ℤ := w0+w1+w2+w3
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let Lb : ℤ := max 0 (max b1 b2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    (Lb + Lz ≤ (w2*w3+r1*w3)) := by
  intro M b1 b2 z1 z2 z3 z4 Lb Lz
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W112 : ℤ := (w1+w2+w3)*(r0+(w2+w3))+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW112 : 0 ≤ W112 := hW112_; clear hW112_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (r1*w3+w2*w3) (by ring)
  · exact le1 (D22+r1*w3) (by dsimp only [D22,z1];ring)
  · exact le1 (W223+r1*w3) (by dsimp only [W223,z2];ring)
  · exact le1 (W103+r0*w2+r1*w3) (by dsimp only [M,W103,z3];ring)
  · exact le1 (C2+r0*w3+r1*w3) (by dsimp only [C2,M,z4];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+r0*sp+r0*w0+w2*w3) (by dsimp only [M,W223,b1,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W203+r1*sp+w2*w3) (by dsimp only [M,W203,b1,sp];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W222+r0*sp+r0*w0) (by dsimp only [M,W222,b1,sp,z1];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+r0*w2+r1*w2) (by dsimp only [M,W202,b1,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (2*W223+r0*sp+r0*w0) (by dsimp only [M,W223,b1,sp,z2];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W203+W223+r1*sp) (by dsimp only [M,W203,W223,b1,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W103+W223+r0*sp+r0*w0+r0*w2) (by dsimp only [M,W103,W223,b1,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W103+W203+r1*sp+r0*w2) (by dsimp only [M,W103,W203,b1,sp,z3];ring)
  · exact le1 (W223+C2+r0*w0+r0*w1) (by dsimp only [C2,M,W223,b1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+w1*w2*w3+w2^2*w3+w2*w3^2) (by dsimp only [C12,M,b2];ring)
  · exact leM (w1+w2+w3) (w2*W112+w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W112,b2,z1];ring)
  · exact leM (w1+w2+2*w3) (w1*W101+w2*W223+2*w3*W223+r0*w0*w2+2*r0*w0*w3+r0*w2*w3+2*r0*w3^2+r1*w2*w3+2*r1*w3^2+r2*w1*w2+w1*w2*w3) (by dsimp only [M,W101,W223,b2,z2];ring)
  · exact le1 (W223+C1+r0*w0+r0*w2) (by dsimp only [C1,M,W223,b2,z3];ring)
  · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+2*r0*w2*w3+2*r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,b2,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW102_ hW103_ hW112_ hW113_ hW123_ hW202_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_sh_u4_A :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (2 * Lz + L1b ≤ (w2*w3+r1*w2) + (w2*w3+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W112 : ℤ := (w1+w2+w3)*(r0+(w2+w3))+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW112 : 0 ≤ W112 := hW112_; clear hW112_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W123 : ℤ := (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW123 : 0 ≤ W123 := hW123_; clear hW123_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine two_mul_max5_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w2+w3) (w1*w1*L1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2+2*w1*w2*w3+2*w2^2*w3+2*w2*w3^2) (by dsimp only [L1,p1];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*w1*w2*w3+2*w2^2*w3+2*w2*w3^2) (by dsimp only [C1,M,p2];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+2*w2*w3) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+2*w2*w3) (by dsimp only [M,W222,p3,sp];ring)
  · exact leM (w1+w2+w3) (2*w2*W222+2*w1*D22+w1*w1*L1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2+2*r3*w2*w3) (by dsimp only [D22,L1,W222,p1,z1];ring)
  · exact leM (w1+2*w2+w3) (2*w2*W222+w1*C12+w1*D22+2*w2*D22+2*r0*w0*w2+r0*w0*w3+2*r0*w2^2+3*r0*w2*w3+r0*w3^2+2*r1*w2^2+3*r1*w2*w3+r1*w3^2+2*r3*w2*w3) (by dsimp only [C12,D22,M,W222,p2,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+2*D22+r1*sp) (by dsimp only [D22,M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+2*D22+r0*sp+r0*w0) (by dsimp only [D22,M,W222,p3,sp,z1];ring)
  · exact leM (w1+w2+3*w3) (2*w1*W113+2*w2*W223+6*w3*W223+w1*w1*L1+r1*w2^2+4*r1*w2*w3+3*r1*w3^2+r2*w1^2+r3*w1^2) (by dsimp only [L1,W113,W223,p1,z2];ring)
  · exact leM (w1+w2+2*w3) (w1*W223+2*w2*W223+4*w3*W223+w1*C13+r0*w0*w2+2*r0*w0*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2^2+3*r1*w2*w3+2*r1*w3^2) (by dsimp only [C13,M,W223,p2,z2];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+2*W223+r1*sp) (by dsimp only [M,W202,W223,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+2*W223+r0*sp+r0*w0) (by dsimp only [M,W222,W223,p3,sp,z2];ring)
  · exact leM (w1+w2+w3) (w1*W103+2*w3*W103+2*w2*W223+w1*C13+2*r0*w0*w2+r0*w1^2+2*r0*w1*w2+2*r0*w2^2+r1*w2^2+r1*w3^2+2*w1*w2*w3) (by dsimp only [C13,M,W103,W223,p1,z3];ring)
  · exact leM (3*w1+3*w2+w3) (w1*W103+w3*W103+2*w2*W113+w3*W123+2*w1*W223+4*w2*W223+3*w1*C13+5*r0*w0*w1+9*r0*w0*w2+2*r0*w0*w3+6*r0*w1*w2+9*r0*w2^2+3*r1*w2^2+4*w1*w2*w3) (by dsimp only [C13,M,W103,W113,W123,W223,p2,z3];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (2*W103+W222+r0*sp+r0*w0+r0*w2) (by dsimp only [M,W103,W222,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (2*W103+W202+r1*sp+2*r0*w2+r1*w2) (by dsimp only [M,W103,W202,p3,sp,z3];ring)
  · exact leM (w1+w2+w3) (2*w2*W102+w1*C2+w1*C12+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+2*r0*w2*w3+2*r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*r3*w2*w3) (by dsimp only [C12,C2,M,W102,p1,z4];ring)
  · exact leM (w1+w2+w3) (w2*W102+w2*W112+w1*C2+w1*C12+r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+3*r0*w2*w3+3*r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*r3*w2*w3) (by dsimp only [C12,C2,M,W102,W112,p2,z4];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W222+2*C2+r0*sp+r0*w0+r0*w3) (by dsimp only [C2,M,W222,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+2*C2+r1*sp+2*r0*w3+r1*w3) (by dsimp only [C2,M,W202,p3,sp,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW122_ hW123_ hW202_ hW203_ hW212_ hW213_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_sh_sum_A :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b + L3b + 1 ≤ (r1*w1) + (w2*w3+r1*w2) + (w2*w3+r1*w3)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W122 : ℤ := (w1+w2+w3)*((r0+r1)+(w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW122 : 0 ≤ W122 := hW122_; clear hW122_
  let W123 : ℤ := (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW123 : 0 ≤ W123 := hW123_; clear hW123_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W212 : ℤ := (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW212 : 0 ≤ W212 := hW212_; clear hW212_
  let W213 : ℤ := (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW213 : 0 ≤ W213 := hW213_; clear hW213_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  refine max3_add_max3_add_max3_add_one_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact lt1 (W222+w1^2) (by dsimp only [W222,p1,q1,s1];ring)
  · exact ltM (w1+w2+w3) (w1*W102+w3*W202+w2*W212+r0*w0*w2+r0*w1^2+3*r0*w1*w2+r0*w2^2+r0*w2*w3+r1*w2^2+2*r1*w2*w3+r1*w3^2+w1^3) (by dsimp only [M,W102,W202,W212,p1,q1,s2];ring)
  · exact ltM (w1+w2+w3) (w2*W101+w2*W222+w1*C12+w1*w2*L1+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w1*w2+r1*w2*w3+r1*w3^2+r3*w1*w2+2*r3*w2*w3+w1^3+w1^2*w3) (by dsimp only [C12,L1,M,W101,W222,p1,q1,s3];ring)
  · exact ltM (2*w1+2*w2+6*w3) (w1*W101+w1*W202+2*w2*W202+2*w3*W202+4*w3*W222+4*r0*w0*w3+2*r0*w1^2+8*r0*w1*w3+8*r0*w3^2+2*r1*w2^2+4*r1*w2*w3+2*r1*w3^2+w1^3+4*w1^2*w3) (by dsimp only [M,W101,W202,W222,p1,q2,s1];ring)
  · exact lt1 (W222+2*r0*w0+2*r0*w1+w1^2) (by dsimp only [M,W222,p1,q2,s2];ring)
  · exact ltM (w1+w2+w3) (2*w2*W102+2*w1*C12+2*r0*w0*w3+2*r0*w1^2+2*r0*w1*w3+2*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*r3*w2*w3) (by dsimp only [C12,M,W102,p1,q2,s3];ring)
  · exact ltM (2*w1+w2+w3) (w1*W123+w2*W123+w2*W213+w1*W223+w3*W223+2*w1*C13+w3*C13+r0*w0*w2+r0*w1*w2+r0*w2^2+r1*w2^2+r1*w2*w3+2*w1^3) (by dsimp only [C13,M,W123,W213,W223,p1,q3,s1];ring)
  · exact ltM (4*w1+3*w2+3*w3) (6*w3*W103+5*w2*W123+2*w1*W203+w2*W213+6*w1*C13+6*r0*w0*w2+4*r0*w1^2+8*r0*w1*w2+6*r0*w2^2+r1*w1*w3+3*r1*w2^2+r1*w2*w3+3*r1*w3^2+2*w1^3+2*w1^2*w3+w1*w2*w3) (by dsimp only [C13,M,W103,W123,W203,W213,p1,q3,s2];ring)
  · exact lt1 (W222+2*C1+w1^2) (by dsimp only [C1,M,W222,p1,q3,s3];ring)
  · exact ltM (w1+2*w2+2*w3) (w1*W101+w2*W212+w2*W222+2*w3*W222+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2^2+4*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w1*w3+r1*w2^2+r1*w2*w3) (by dsimp only [M,W101,W212,W222,p2,q1,s1];ring)
  · exact lt1 (W222+2*r0*w0+2*r0*w2+w1^2) (by dsimp only [M,W222,p2,q1,s2];ring)
  · exact ltM (w1+w2+w3) (w2*W102+w2*W122+2*w1*C12+r0*w0*w2+2*r0*w0*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w2*w3+r1*w3^2+2*r3*w2*w3) (by dsimp only [C12,M,W102,W122,p2,q1,s3];ring)
  · exact lt1 (W222+2*r0*w0+2*r0*w3+w1^2) (by dsimp only [M,W222,p2,q2,s1];ring)
  · exact lt1 (W222+3*r0*w0+r0*w1+r0*w2+r0*w3+w1^2) (by dsimp only [M,W222,p2,q2,s2];ring)
  · exact ltM (w1+w2+w3) (w2*W101+w2*W222+w1*C12+w1*w2*L1+2*r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+3*r0*w2*w3+3*r0*w3^2+r1*w1*w2+r1*w2*w3+r1*w3^2+r3*w1*w2+2*r3*w2*w3+w1^3+w1^2*w3) (by dsimp only [C12,L1,M,W101,W222,p2,q2,s3];ring)
  · exact ltM (w1+w2+w3) (w3*W103+w3*W123+2*w2*W223+2*w1*C13+2*r0*w0*w2+r0*w0*w3+2*r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+r1*w2^2+2*w1*w2*w3) (by dsimp only [C13,M,W103,W123,W223,p2,q3,s1];ring)
  · exact ltM (4*w1+3*w2+2*w3) (5*w2*W123+2*w1*W203+2*w3*W203+w2*W213+2*w3*W223+6*w1*C13+4*r0*w0*w1+9*r0*w0*w2+4*r0*w0*w3+9*r0*w1*w2+9*r0*w2^2+3*r0*w2*w3+3*r1*w2^2+2*w1^3+w1*w2*w3+4*w1*w3^2) (by dsimp only [C13,M,W123,W203,W213,W223,p2,q3,s2];ring)
  · exact ltM (2*w1+3*w2+3*w3) (6*w1*W101+w2*W101+w3*W101+2*w2*W222+2*w3*W222+8*r0*w0*w2+8*r0*w0*w3+4*r0*w2^2+8*r0*w2*w3+4*r0*w3^2+2*r1*w1^2+r1*w1*w2+r1*w1*w3+r1*w2^2+2*r1*w2*w3+r1*w3^2+4*r2*w1*w2+4*r2*w1*w3+4*r3*w1*w3) (by dsimp only [M,W101,W222,p2,q3,s3];ring)
  · exact lt1 (W202+W223+w2*L2+r3*w2) (by dsimp only [L2,M,W202,W223,p3,q1,s1];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact lt1 (W202+W222+r0*sp+r0*w0+r0*w2) (by dsimp only [M,W202,W222,p3,q1,s2,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact lt1 (2*W202+r1*sp+2*r0*w2+r1*w2) (by dsimp only [M,W202,p3,q1,s2,sp];ring)
  · exact lt1 (W222+2*C2+w1^2) (by dsimp only [C2,M,W222,p3,q1,s3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact lt1 (W202+W222+r0*sp+r0*w0+r0*w3) (by dsimp only [M,W202,W222,p3,q2,s1,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact lt1 (2*W202+r1*sp+2*r0*w3+r1*w3) (by dsimp only [M,W202,p3,q2,s1,sp];ring)
  · exact lt1 (W202+W222+2*r0*w0+2*r0*w1) (by dsimp only [M,W202,W222,p3,q2,s2];ring)
  · exact ltM (w1+w2+w3) (2*w2*W102+w1*W202+w2*W202+w3*W222+w1*C2+w1*C12+3*r0*w0*w3+r0*w1^2+3*r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w1*w3+r1*w2^2+r1*w2*w3+2*r3*w2*w3) (by dsimp only [C12,C2,M,W102,W202,W222,p3,q2,s3];ring)
  · exact lt1 (2*W103+W222+w1^2) (by dsimp only [M,W103,W222,p3,q3,s1];ring)
  · exact ltM (2*w1+4*w2+2*w3) (w1*W101+4*w1*W103+8*w2*W103+4*w3*W103+w1*W202+2*w3*W202+4*w2*W222+4*r0*w0*w2+2*r0*w1^2+8*r0*w1*w2+4*r0*w2^2+2*r1*w1*w2+2*r1*w2*w3+2*r1*w3^2+w1^3+2*w1^2*w2) (by dsimp only [M,W101,W103,W202,W222,p3,q3,s2];ring)
  · exact lt1 (W101+W222+2*r0*w0+w1^2) (by dsimp only [M,W101,W222,p3,q3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_b1_u1_A :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b + Lb ≤ (w1*w2) + (w2*w3+r1*w3)) ∧ (L3b + La ≤ (w1*w3) + (w2*w3+r1*w2)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (w2*L1+r1*w3+r3*w2) (by dsimp only [L1,q1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W223+w2*L1+r0*sp+r0*w0+r3*w2) (by dsimp only [L1,M,W223,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+r1*sp+r0*w2+w1*w2) (by dsimp only [M,W202,b1,q1,sp];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+r0*w1*w2+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,b2,q1];ring)
    · exact le1 (C2+r0*w1+r0*w3+r1*w3) (by dsimp only [C2,M,q2];ring)
    · exact le1 (W223+C2+r0*w0+2*r0*w1) (by dsimp only [C2,M,W223,b1,q2];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1^2+r0*w1*w2+2*r0*w1*w3+2*r0*w2*w3+2*r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,b2,q2];ring)
    · exact le1 (C13+r0*w2+r1*w3) (by dsimp only [C13,M,q3];ring)
    · exact leM (w1+w2+w3) (w1*W102+2*w2*W103+2*w3*W103+w1*C13+r0*w1^2+2*r0*w1*w2+r0*w2^2+r0*w2*w3+r1*w2*w3+r1*w3^2+r2*w1*w2) (by dsimp only [C13,M,W102,W103,b1,q3];ring)
    · exact le1 (W223+2*C1+r0*w2) (by dsimp only [C1,M,W223,b2,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W113+r1*w2) (by dsimp only [W113,s1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W113+D22+r0*sp+r0*w0) (by dsimp only [D22,M,W113,a1,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+r1*sp+r0*w3+w1*w3) (by dsimp only [M,W202,a1,s1,sp];ring)
    · exact leM (w1+w2) (w2*W113+w1*C13+r0*w0*w2+r0*w1*w3+r0*w2^2+r1*w2^2+w1*w2*w3) (by dsimp only [C13,M,W113,a2,s1];ring)
    · exact le1 (W103+r0*w1+r0*w2+r1*w2) (by dsimp only [M,W103,s2];ring)
    · exact le1 (W103+D22+r0*w0+2*r0*w1) (by dsimp only [D22,M,W103,a1,s2];ring)
    · exact leM (2*w1+2*w2+w3) (w2*W113+w2*W223+2*w1*C13+w3*C13+2*r0*w0*w1+4*r0*w0*w2+r0*w0*w3+2*r0*w1^2+4*r0*w1*w2+r0*w1*w3+4*r0*w2^2+2*r1*w2^2+2*w1*w2*w3) (by dsimp only [C13,M,W113,W223,a2,s2];ring)
    · exact le1 (C12+r0*w3+r1*w2) (by dsimp only [C12,M,s3];ring)
    · exact leM (w1+w2+w3) (w1*W101+2*w2*W102+w1*C2+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3+2*r3*w2*w3) (by dsimp only [C2,M,W101,W102,a1,s3];ring)
    · exact le1 (2*C1+D22+r0*w3) (by dsimp only [C1,D22,M,a2,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW111_ hW112_ hW113_ hW202_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_b1_u2_A :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b ≤ 2*(w1*w2) + (w2*w3+r1*w3)) ∧ (L1b + L3b ≤ 2*(w1*w3) + (w2*w3+r1*w2)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W112 : ℤ := (w1+w2+w3)*(r0+(w2+w3))+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW112 : 0 ≤ W112 := hW112_; clear hW112_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w1+w2+w3) (w2*W111+w1*w1*L1+w1*w2*L1+r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2+r3*w1*w2+r3*w2*w3) (by dsimp only [L1,W111,p1,q1];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+2*r0*w1^2+2*r0*w1*w2+2*r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,p1,q2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*C13+w3*C13+w1*w1*L1+2*r0*w1*w2+r0*w2^2+r0*w2*w3+r1*w2*w3+r1*w3^2+r2*w1^2+r2*w1*w2+r3*w1^2) (by dsimp only [C13,L1,M,W101,p1,q3];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+2*r0*w1*w2+2*r0*w2^2+3*r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,p2,q1];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1^2+2*r0*w1*w2+2*r0*w1*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,p2,q2];ring)
    · exact le1 (W223+2*C1+2*r0*w2) (by dsimp only [C1,M,W223,p2,q3];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W223+C2+w2*L1+r0*sp+r3*w2) (by dsimp only [C2,L1,M,W223,p3,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+w2*L1+r1*sp+r3*w2+w1*w2) (by dsimp only [L1,M,W202,p3,q1,sp];ring)
    · exact le1 (W223+2*C2+2*r0*w1) (by dsimp only [C2,M,W223,p3,q2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w1*W102+w3*W102+w2*W103+w3*W103+w2*W112+r0*w0*w2+r0*w1^2+2*r0*w1*w2+r1*w2*w3+r1*w3^2+r2*w1*w2) (by dsimp only [M,W101,W102,W103,W112,p3,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w1+w2) (w1*W113+w2*W113+w1*w1*L1+r1*w2^2+r2*w1^2+r3*w1^2+w1*w2*w3) (by dsimp only [L1,W113,p1,s1];ring)
    · exact leM (w1+w2) (w2*W103+w1*C13+2*r0*w1^2+2*r0*w1*w2+r0*w2^2+r1*w2^2+w1*w2*w3) (by dsimp only [C13,M,W103,p1,s2];ring)
    · exact leM (2*w1+2*w2+w3) (2*w1*W101+w2*W101+w2*C12+2*w1*w1*L1+r0*w0*w3+3*r0*w1*w3+2*r0*w2*w3+r0*w3^2+2*r1*w2^2+r1*w2*w3+2*r2*w1^2+2*r2*w1*w3+2*r3*w1^2+2*r3*w1*w3+r3*w2*w3+w1*w2*w3) (by dsimp only [C12,L1,M,W101,p1,s3];ring)
    · exact leM (w1+w2) (w2*W113+w1*C13+r0*w0*w2+2*r0*w1*w3+r0*w2^2+r0*w2*w3+r1*w2^2+w1*w2*w3) (by dsimp only [C13,M,W113,p2,s1];ring)
    · exact leM (w1+w2) (w2*W113+w1*C13+r0*w0*w1+2*r0*w0*w2+r0*w1^2+2*r0*w1*w2+r0*w1*w3+2*r0*w2^2+r1*w2^2+w1*w2*w3) (by dsimp only [C13,M,W113,p2,s2];ring)
    · exact le1 (2*C1+D22+2*r0*w3) (by dsimp only [C1,D22,M,p2,s3];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W103+W113+D22+r0*sp) (by dsimp only [D22,M,W103,W113,p3,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W113+W202+r1*sp+w1*w3) (by dsimp only [M,W113,W202,p3,s1,sp];ring)
    · exact le1 (2*W103+D22+2*r0*w1) (by dsimp only [D22,M,W103,p3,s2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w3*W101+2*w2*W102+w1*C2+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r3*w2*w3) (by dsimp only [C2,M,W101,W102,p3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW111_ hW112_ hW123_ hW202_ hW203_ hW222_ hW223_ hC1_ hC2_ hC12_ in
private theorem w4_b1_u3_A :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (w1*w2) + (w2*w3+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W112 : ℤ := (w1+w2+w3)*(r0+(w2+w3))+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW112 : 0 ≤ W112 := hW112_; clear hW112_
  let W123 : ℤ := (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW123 : 0 ≤ W123 := hW123_; clear hW123_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w3) (w1*w1*L1+r1*w3^2+r2*w1^2+r3*w1^2+2*w1*w2*w3+w2*w3^2) (by dsimp only [L1,p1];ring)
  · exact leM (2*w1+3*w2+2*w3) (w2*W111+w2*W222+2*w1*w1*L1+2*w1*w2*L1+w2*w2*L1+2*r1*w2^2+4*r1*w2*w3+2*r1*w3^2+2*r2*w1^2+2*r3*w1^2+2*r3*w1*w2+r3*w2^2+2*r3*w2*w3) (by dsimp only [L1,W111,W222,p1,z1];ring)
  · exact leM (w1+w2+2*w3) (w1*W111+w2*W123+2*w3*W223+r1*w2*w3+2*r1*w3^2+r2*w1*w2) (by dsimp only [W111,W123,W223,p1,z2];ring)
  · exact leM (w1+w2+w3) (w1*W101+w3*W103+w2*W123+r0*w0*w2+r0*w1^2+2*r0*w1*w2+r0*w2^2+r1*w3^2+r2*w1*w2) (by dsimp only [M,W101,W103,W123,p1,z3];ring)
  · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+r0*w1^2+r0*w1*w2+r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w1*w2+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+w1*w2*w3+w2^2*w3+w2*w3^2) (by dsimp only [C12,M,p2];ring)
  · exact leM (w1+w2+w3) (w2*W112+w1*C12+r0*w0*w2+r0*w0*w3+r0*w1*w2+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W112,p2,z1];ring)
  · exact leM (w1+w2+2*w3) (w1*W101+w2*W223+2*w3*W223+r0*w0*w2+2*r0*w0*w3+r0*w1*w2+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2*w3+2*r1*w3^2+r2*w1*w2+w1*w2*w3) (by dsimp only [M,W101,W223,p2,z2];ring)
  · exact le1 (W223+C1+r0*w0+2*r0*w2) (by dsimp only [C1,M,W223,p2,z3];ring)
  · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w2+r0*w1*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,p2,z4];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+C2+r0*sp+w2*w3) (by dsimp only [C2,M,W223,p3,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+w1*w2+w2*w3) (by dsimp only [M,W202,p3,sp];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W222+C2+r0*sp) (by dsimp only [C2,M,W222,p3,sp,z1];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+w2*L1+r1*sp+r1*w2+r3*w2) (by dsimp only [L1,M,W202,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (2*W223+C2+r0*sp) (by dsimp only [C2,M,W223,p3,sp,z2];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+W223+r1*sp+w1*w2) (by dsimp only [M,W202,W223,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W102+W223+r0*sp+r0*w0+r0*w2) (by dsimp only [M,W102,W223,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W102+W203+r1*sp+r0*w2) (by dsimp only [M,W102,W203,p3,sp,z3];ring)
  · exact le1 (W223+2*C2+r0*w1) (by dsimp only [C2,M,W223,p3,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW111_ hW113_ hW123_ hW202_ hW222_ hW223_ hC1_ hC2_ hC13_ hD22_ in
private theorem w4_b1_u4_A :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (w1*w3) + (w2*w3+r1*w2)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W123 : ℤ := (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW123 : 0 ≤ W123 := hW123_; clear hW123_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w2) (w1*w1*L1+r1*w2^2+r2*w1^2+r3*w1^2+2*w1*w2*w3+w2^2*w3) (by dsimp only [L1,p1];ring)
  · exact leM (w1+2*w2+w3) (w1*W111+w2*W222+w2*D22+2*r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3+r3*w2*w3+w1*w2*w3) (by dsimp only [D22,W111,W222,p1,z1];ring)
  · exact leM (w1+w2+w3) (w1*W113+w3*W113+w2*W123+w1*w1*L1+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2) (by dsimp only [L1,W113,W123,p1,z2];ring)
  · exact leM (w1+w2) (w2*W103+w1*C13+r0*w1^2+r0*w1*w2+r0*w2^2+r1*w2^2+w1*w2*w3) (by dsimp only [C13,M,W103,p1,z3];ring)
  · exact leM (w1+w2+w3) (w1*W101+w2*W102+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3+r3*w2*w3) (by dsimp only [M,W101,W102,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C13+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3+w1*w2*w3+w2^2*w3+w2*w3^2) (by dsimp only [C13,M,p2];ring)
  · exact leM (w1+2*w2+w3) (w1*W101+w2*W222+w2*D22+2*r0*w0*w2+r0*w0*w3+r0*w1*w3+2*r0*w2^2+3*r0*w2*w3+r0*w3^2+2*r1*w2^2+r1*w2*w3+r2*w1*w3+r3*w1*w3+r3*w2*w3+w1*w2*w3) (by dsimp only [D22,M,W101,W222,p2,z1];ring)
  · exact leM (w1+w2+w3) (w2*W223+w3*W223+w1*C13+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+w1*w2*w3+w1*w3^2) (by dsimp only [C13,M,W223,p2,z2];ring)
  · exact leM (w1+w2) (w2*W113+w1*C13+r0*w0*w1+2*r0*w0*w2+r0*w1*w2+r0*w1*w3+2*r0*w2^2+r1*w2^2+w1*w2*w3) (by dsimp only [C13,M,W113,p2,z3];ring)
  · exact le1 (C1+D22+r0*w0+2*r0*w3) (by dsimp only [C1,D22,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W103+D22+r0*sp+w2*w3) (by dsimp only [D22,M,W103,p3,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+w1*w3+w2*w3) (by dsimp only [M,W202,p3,sp];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W103+2*D22+r0*sp) (by dsimp only [D22,M,W103,p3,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+w2*L2+r1*sp+r3*w2+w1*w3) (by dsimp only [L2,M,W202,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W103+W222+r0*sp) (by dsimp only [M,W103,W222,p3,sp,z2];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W113+W202+r1*sp+r1*w3) (by dsimp only [M,W113,W202,p3,sp,z2];ring)
  · exact le1 (2*W103+D22+r0*w1) (by dsimp only [D22,M,W103,p3,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W102+w2*L2+r0*sp+r0*w0+r0*w3+r3*w2) (by dsimp only [L2,M,W102,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+C2+r1*sp+r0*w3+w1*w3) (by dsimp only [C2,M,W202,p3,sp,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW202_ hW203_ hW222_ hW223_ hC2_ hC12_ hC13_ hD02_ hD22_ in
private theorem w4_b2_u1_A (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b + Lb ≤ (r1*w2) + (w2*w3+r1*w3)) ∧ (L3b + La ≤ (r1*w3) + (w2*w3+r1*w2)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (D22+r1*w3) (by dsimp only [D22,q1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W222+r0*sp+r0*w0) (by dsimp only [M,W222,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+r1*sp+r0*w2+r1*w2) (by dsimp only [M,W202,b1,q1,sp];ring)
    · exact leM (w1+w2+w3) (w2*W102+w1*C12+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W102,b2,q1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (D22+r0*sp+r0*w0+r0*w3+r1*w3) (by dsimp only [D22,M,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (D02+r1*sp+r0*w3+r1*w3) (by dsimp only [D02,M,q2,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W222+r0*sp+2*r0*w0+r0*w1) (by dsimp only [M,W222,b1,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+r1*sp+r0*w0+r0*w1+r0*w3+r1*w3) (by dsimp only [M,W202,b1,q2,sp];ring)
    · exact le1 (C2+w1*R1+r0*w0+2*r0*w3+r1*w2+r1*w3) (by dsimp only [C2,M,R1,b2,q2];ring)
    · exact leM (w1+w2) (w2*W103+w1*C13+r0*w2^2+r1*w1*w3+r1*w2^2+r1*w2*w3+w1*w2*w3) (by dsimp only [C13,M,W103,q3];ring)
    · exact le1 (2*W103+w1*R1+r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W103,b1,q3];ring)
    · exact leM (2*w1+2*w2+3*w3) (w1*W101+w2*W223+w3*W223+3*w1*C13+w2*C13+2*w3*C13+3*r0*w0*w2+4*r0*w0*w3+2*r0*w2^2+4*r0*w2*w3+2*r0*w3^2+2*r1*w2^2+4*r1*w2*w3+2*r1*w3^2+r2*w1*w2+2*r2*w1*w3+2*r3*w1*w3) (by dsimp only [C13,M,W101,W223,b2,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W223+r1*w2) (by dsimp only [W223,s1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W222+r0*sp+r0*w0) (by dsimp only [M,W222,a1,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+r1*sp+r0*w3+r1*w3) (by dsimp only [M,W202,a1,s1,sp];ring)
    · exact leM (w1+w2+w3) (w2*W223+w3*W223+w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+w1*w2*w3+w1*w3^2) (by dsimp only [C13,M,W223,a2,s1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W223+r0*sp+r0*w0+r0*w2+r1*w2) (by dsimp only [M,W223,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W203+r1*sp+r0*w2+r1*w2) (by dsimp only [M,W203,s2,sp];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W222+r0*sp+2*r0*w0+r0*w1) (by dsimp only [M,W222,a1,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+r1*sp+r0*w0+r0*w1+r0*w2+r1*w2) (by dsimp only [M,W202,a1,s2,sp];ring)
    · exact le1 (W103+w1*R1+r0*w0+2*r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W103,a2,s2];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w1*w2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W101,s3];ring)
    · exact le1 (2*C2+w1*R1+r0*w3+r1*w2+r1*w3) (by dsimp only [C2,M,R1,a1,s3];ring)
    · exact leM (3*w1+4*w2+3*w3) (3*w1*W101+2*w2*W101+w2*W222+3*w1*C12+w2*D22+6*r0*w0*w2+6*r0*w0*w3+2*r0*w2^2+6*r0*w2*w3+3*r0*w3^2+2*r1*w2^2+6*r1*w2*w3+3*r1*w3^2+3*r2*w1*w2+3*r2*w1*w3+3*r3*w1*w3+3*r3*w2*w3+w1*w2^2) (by dsimp only [C12,D22,M,W101,W222,a2,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW103_ hW123_ hW202_ hW203_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ in
private theorem w4_b2_u2_A (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b ≤ 2*(r1*w2) + (w2*w3+r1*w3)) ∧ (L1b + L3b ≤ 2*(r1*w3) + (w2*w3+r1*w2)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W123 : ℤ := (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW123 : 0 ≤ W123 := hW123_; clear hW123_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (D22+w1*R1+r1*w2+r1*w3) (by dsimp only [D22,R1,p1,q1];ring)
    · exact leM (w1+w2+w3) (w2*W202+w1*C2+w1*w1*R1+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w2*w3+r0*w3^2+2*r1*w2^2+3*r1*w2*w3+r1*w3^2+r3*w2*w3+w1^2*w3) (by dsimp only [C2,M,R1,W202,p1,q2];ring)
    · exact leM (w1+w2+w3) (w2*W123+w1*C13+w3*C13+w1*w1*L1+r0*w0*w2+r0*w2^2+2*r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2) (by dsimp only [C13,L1,M,W123,p1,q3];ring)
    · exact leM (w1+2*w2+w3) (w2*W222+w1*C12+w2*D22+2*r0*w0*w2+r0*w0*w3+2*r0*w2^2+3*r0*w2*w3+r0*w3^2+2*r1*w2^2+3*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,D22,M,W222,p2,q1];ring)
    · exact le1 (D22+w1*R1+2*r0*w0+2*r0*w3+r1*w2+r1*w3) (by dsimp only [D22,M,R1,p2,q2];ring)
    · exact leM (2*w1+2*w2+3*w3) (2*w2*W223+w3*W223+4*w1*C13+2*w3*C13+4*r0*w0*w2+4*r0*w0*w3+4*r0*w2^2+6*r0*w2*w3+2*r0*w3^2+4*r1*w2^2+6*r1*w2*w3+2*r1*w3^2+2*r2*w1*w3+2*r3*w1*w3) (by dsimp only [C13,M,W223,p2,q3];ring)
    · by_cases hs : 0 ≤ w2 + w3 - w1
      · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
        exact le1 (W202+D22+r1*sp) (by dsimp only [D22,M,W202,p3,q1,sp];ring)
      · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
        exact le1 (W222+D22+r0*sp+r0*w0) (by dsimp only [D22,M,W222,p3,q1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W222+D22+2*r0*sp+2*r0*w0) (by dsimp only [D22,M,W222,p3,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+D02+2*r1*sp+r0*w3+r1*w3) (by dsimp only [D02,M,W202,p3,q2,sp];ring)
    · exact le1 (2*W103+D22+w1*R1+r1*w2+r1*w3) (by dsimp only [D22,M,R1,W103,p3,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W223+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W223,p1,s1];ring)
    · exact leM (w1+w2+w3) (w1*W103+w3*W203+w2*W223+w1*w1*R1+r0*w0*w2+r0*w1^2+2*r0*w1*w2+r0*w2^2+r1*w2^2+2*r1*w2*w3+2*r1*w3^2+w1^2*w2) (by dsimp only [M,R1,W103,W203,W223,p1,s2];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C12+w1*w1*L1+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2^2+3*r1*w2*w3+2*r1*w3^2+r2*w1^2+r3*w1^2+r3*w2*w3) (by dsimp only [C12,L1,M,W101,p1,s3];ring)
    · exact leM (w1+w2+2*w3) (w2*W223+2*w3*W223+w1*C13+r0*w0*w2+2*r0*w0*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2^2+3*r1*w2*w3+2*r1*w3^2) (by dsimp only [C13,M,W223,p2,s1];ring)
    · exact le1 (W223+w1*R1+2*r0*w0+2*r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W223,p2,s2];ring)
    · exact leM (w1+w2+w3) (w2*W101+w1*C1+w1*C12+r0*w0*w2+2*r0*w0*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2^2+3*r1*w2*w3+2*r1*w3^2+r3*w2*w3) (by dsimp only [C1,C12,M,W101,p2,s3];ring)
    · by_cases hs : 0 ≤ w2 + w3 - w1
      · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
        exact le1 (W202+W223+r1*sp) (by dsimp only [M,W202,W223,p3,s1,sp];ring)
      · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
        exact le1 (W222+W223+r0*sp+r0*w0) (by dsimp only [M,W222,W223,p3,s1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W222+W223+2*r0*sp+2*r0*w0) (by dsimp only [M,W222,W223,p3,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+W203+2*r1*sp+r0*w2+r1*w2) (by dsimp only [M,W202,W203,p3,s2,sp];ring)
    · exact le1 (W223+2*C2+w1*R1+r1*w2+r1*w3) (by dsimp only [C2,M,R1,W223,p3,s3];ring)

include hr0 hr1 hr3 hw0 hw1 hw2 hw3 hW102_ hW103_ hW202_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_b2_u3_A (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (r1*w2) + (w2*w3+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (w1*R1+r1*w2+r1*w3+w2*w3) (by dsimp only [R1,p1];ring)
  · exact le1 (D22+w1*R1+r1*w2+r1*w3) (by dsimp only [D22,R1,p1,z1];ring)
  · exact le1 (W223+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W223,p1,z2];ring)
  · exact le1 (W103+w1*R1+r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W103,p1,z3];ring)
  · exact le1 (C2+w1*R1+r0*w3+r1*w2+r1*w3) (by dsimp only [C2,M,R1,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+w1*w2*w3+w2^2*w3+w2*w3^2) (by dsimp only [C1,M,p2];ring)
  · exact leM (w1+2*w2+w3) (w2*W222+w1*C12+w2*D22+2*r0*w0*w2+r0*w0*w3+2*r0*w2^2+3*r0*w2*w3+r0*w3^2+2*r1*w2^2+3*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,D22,M,W222,p2,z1];ring)
  · exact leM (w1+w2+2*w3) (w2*W223+2*w3*W223+w1*C13+r0*w0*w2+2*r0*w0*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2^2+3*r1*w2*w3+2*r1*w3^2) (by dsimp only [C13,M,W223,p2,z2];ring)
  · exact leM (w1+w2+w3) (w2*W223+w3*W223+w1*C13+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r1*w2^2+r1*w2*w3+w1*w2*w3+w1*w3^2) (by dsimp only [C13,M,W223,p2,z3];ring)
  · exact leM (w1+w2+w3) (w2*W102+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W102,p2,z4];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+w2*w3) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+w2*w3) (by dsimp only [M,W222,p3,sp];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+D22+r1*sp) (by dsimp only [D22,M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+D22+r0*sp+r0*w0) (by dsimp only [D22,M,W222,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+W223+r1*sp) (by dsimp only [M,W202,W223,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+W223+r0*sp+r0*w0) (by dsimp only [M,W222,W223,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W103+W222+r0*sp+r0*w0) (by dsimp only [M,W103,W222,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W103+W202+r1*sp+r0*w2+r1*w2) (by dsimp only [M,W103,W202,p3,sp,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W222+C2+r0*sp+r0*w0) (by dsimp only [C2,M,W222,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+C2+r1*sp+r0*w3+r1*w3) (by dsimp only [C2,M,W202,p3,sp,z4];ring)

include hr0 hr1 hr3 hw0 hw1 hw2 hw3 hW102_ hW103_ hW202_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_b2_u4_A (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (r1*w3) + (w2*w3+r1*w2)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (w1*R1+r1*w2+r1*w3+w2*w3) (by dsimp only [R1,p1];ring)
  · exact le1 (D22+w1*R1+r1*w2+r1*w3) (by dsimp only [D22,R1,p1,z1];ring)
  · exact le1 (W223+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W223,p1,z2];ring)
  · exact le1 (W103+w1*R1+r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W103,p1,z3];ring)
  · exact le1 (C2+w1*R1+r0*w3+r1*w2+r1*w3) (by dsimp only [C2,M,R1,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+w1*w2*w3+w2^2*w3+w2*w3^2) (by dsimp only [C1,M,p2];ring)
  · exact leM (w1+2*w2+w3) (w2*W222+w1*C12+w2*D22+2*r0*w0*w2+r0*w0*w3+2*r0*w2^2+3*r0*w2*w3+r0*w3^2+2*r1*w2^2+3*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,D22,M,W222,p2,z1];ring)
  · exact leM (w1+w2+2*w3) (w2*W223+2*w3*W223+w1*C13+r0*w0*w2+2*r0*w0*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2^2+3*r1*w2*w3+2*r1*w3^2) (by dsimp only [C13,M,W223,p2,z2];ring)
  · exact leM (w1+w2+w3) (w2*W223+w3*W223+w1*C13+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r1*w2^2+r1*w2*w3+w1*w2*w3+w1*w3^2) (by dsimp only [C13,M,W223,p2,z3];ring)
  · exact leM (w1+w2+w3) (w2*W102+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r3*w2*w3) (by dsimp only [C12,M,W102,p2,z4];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+w2*w3) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+w2*w3) (by dsimp only [M,W222,p3,sp];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+D22+r1*sp) (by dsimp only [D22,M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+D22+r0*sp+r0*w0) (by dsimp only [D22,M,W222,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+W223+r1*sp) (by dsimp only [M,W202,W223,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+W223+r0*sp+r0*w0) (by dsimp only [M,W222,W223,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W103+W222+r0*sp+r0*w0) (by dsimp only [M,W103,W222,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W103+W202+r1*sp+r0*w2+r1*w2) (by dsimp only [M,W103,W202,p3,sp,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W222+C2+r0*sp+r0*w0) (by dsimp only [C2,M,W222,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+C2+r1*sp+r0*w3+r1*w3) (by dsimp only [C2,M,W202,p3,sp,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW202_ hW203_ hW212_ hW213_ hW303_ hW313_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_sh_u1_B (hB2_ : 0 ≤ w3-w2) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b ≤ (r2*w2+r1*w2)) ∧ (L3b ≤ (r2*w2+r1*w3)) ∧ (2 * La + L3b ≤ (r1*w1) + (r2*w2+r1*w2)) ∧ (2 * Lb + L2b ≤ (r1*w1) + (r2*w2+r1*w3)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W212 : ℤ := (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW212 : 0 ≤ W212 := hW212_; clear hW212_
  let W213 : ℤ := (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW213 : 0 ≤ W213 := hW213_; clear hW213_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W313 : ℤ := w3*(r0+w3)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW313 : 0 ≤ W313 := hW313_; clear hW313_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let B2 : ℤ := w3-w2; have hB2 : 0 ≤ B2 := hB2_; clear hB2_
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (w2^2) (by dsimp only [q1];ring)
    · exact leM (w0+w1+w2+w3) (w2*w2*L0+r0*w0^2+2*r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2) (by dsimp only [L0,M,q2];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1) (w2*W103+sp*C13+r2*w1*w2+w1*w2^2) (by dsimp only [C13,M,W103,q3,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+2*w1*C13+sp*W303+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W103,W303,q3,sp];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (W323) (by dsimp only [W323,s1];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W323+r0*sp+r0*w0) (by dsimp only [M,W323,s2,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+r1*sp) (by dsimp only [M,W303,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,s3];ring)
  ·
    refine two_mul_max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W313) (by dsimp only [W313,s1];ring)
    · exact le1 (W303) (by dsimp only [M,W303,s2];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w3^2+r1*w1^2+2*r1*w1*w2+r1*w2^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,s3];ring)
    · exact leM (w0+w1+w2+w3) (w0*W202+w1*W202+w2*W202+w3*W202+w2*w2*L0+r0*w0^2+2*r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2) (by dsimp only [L0,M,W202,a1,s1];ring)
    · exact le1 (W202+2*r0*w0+2*r0*w1+w2^2) (by dsimp only [M,W202,a1,s2];ring)
    · exact leM (w1+w2+w3) (w2*W102+w2*W202+2*w1*C2+w2*C12+r0*w0*w1+3*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+2*r3*w2*w3+w1^3+w1^2*w3) (by dsimp only [C12,C2,M,W102,W202,a1,s3];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1) (w1*W212+2*sp*C1+2*r0*w0*w2+2*r2*w1*w2+w1*w2^2) (by dsimp only [C1,M,W212,a2,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2) (w1*W213+w1*C13+sp*W303+2*r0*w0*w1+r0*w0*w2+r0*w2^2+r0*w2*w3+2*r2*w1*w2+w1^3+w1^2*w2) (by dsimp only [C13,M,W213,W303,a2,s1,sp];ring)
    · exact leM (2*w1+w2) (w2*W303+2*w1*C13+4*r0*w0*w1+2*r0*w0*w2+4*r0*w1*w2+2*r0*w2^2+2*r2*w1*w2+2*w1^3) (by dsimp only [C13,M,W303,a2,s2];ring)
    · exact leM (w1+w2+w3) (2*w1*W101+w1*C1+3*r0*w0*w2+3*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+2*r2*w1*w2+2*r2*w1*w3+2*r3*w1*w3+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C1,M,W101,a2,s3];ring)
  ·
    refine two_mul_max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w1+w2+w3) (w2*w2*L1+r1*w1^2+2*r1*w1*w3+r1*w3^2+r2*w2^2+r3*w2^2) (by dsimp only [L1,q1];ring)
    · exact leM (w1+w2+w3) (w2*C2+r0*w0*w1+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w1^2+2*r1*w1*w3+r1*w3^2+r2*w2^2) (by dsimp only [C2,M,q2];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1) (w2*W103+r1*w1*sp+sp*C13+r1*w1*w3+r2*w1*w2+w1*w2^2) (by dsimp only [C13,M,W103,q3,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+2*w1*C13+r1*w1*B2+2*r1*w2*B2+sp*W303+3*r1*w1^2+2*r1*w1*w3+4*r2*w1*w2+w1^3) (by dsimp only [B2,C13,M,W103,W303,q3,sp];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W202+W323+r0*sp+r0*w0) (by dsimp only [M,W202,W323,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (2*W203+r1*sp+w2^2) (by dsimp only [M,W203,b1,q1,sp];ring)
    · exact le1 (W202+W323+2*r0*w0+2*r0*w1) (by dsimp only [M,W202,W323,b1,q2];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (2*W103+W323+r0*sp+r0*w0+w1^2) (by dsimp only [M,W103,W323,b1,q3,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (2*W103+W303+r1*sp+w1^2) (by dsimp only [M,W103,W303,b1,q3,sp];ring)
    · exact leM (w1+w2+w3) (2*w1*C12+w2*w2*L1+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w3^2+2*r2*w1*w2+r2*w2^2+r3*w2^2) (by dsimp only [C12,L1,M,b2,q1];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+2*r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+2*r0*w2*w3+3*r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2+w1^3+w1^2*w2+w1^2*w3) (by dsimp only [C12,M,b2,q2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*W323+w3*W323+w1*C12+w1*C13+3*r0*w0*w2+3*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+3*r2*w1*w2+r2*w1*w3+r3*w1*w3+w1*w3^2) (by dsimp only [C12,C13,M,W101,W323,b2,q3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW002_ hW101_ hW102_ hW103_ hW223_ hW303_ hW323_ hC1_ hC2_ hC13_ hD22_ in
private theorem w4_sh_u2_B :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    (La + Lz ≤ (r2*w2+r1*w2)) := by
  intro M a1 a2 z1 z2 z3 z4 La Lz
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let W002 : ℤ := (w0+w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w0+w1+w2+w3)*r0+r1*(w1+w2+w3)+r2*(w2+w3)+r3*w3); have hW002 : 0 ≤ W002 := hW002_; clear hW002_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (r1*w2+r2*w2) (by ring)
  · exact le1 (r1*w2+w2^2) (by dsimp only [z1];ring)
  · exact le1 (W323+r1*w2) (by dsimp only [W323,z2];ring)
  · exact leM (w1+w2) (w1*W103+w2*W303+r2*w1*w2) (by dsimp only [M,W103,W303,z3];ring)
  · exact leM (w0+w2+w3) (w2*w2*L0+r0*w0^2+2*r0*w0*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2+w0*w1*w2+w1*w2*w3) (by dsimp only [L0,M,z4];ring)
  · exact leM (w0+w1+w2+w3) (w2*W002+r0*w0^2+2*r0*w0*w1+r0*w0*w3+r0*w1^2+r0*w1*w3+r1*w2^2+r1*w2*w3+r2*w2^2+r2*w2*w3+r3*w2*w3) (by dsimp only [M,W002,a1];ring)
  · exact leM (w0+w1+w2) (w0*D22+w1*D22+w2*w2*L0+r0*w0^2+2*r0*w0*w1+r0*w1^2+r1*w2^2+r3*w2^2+w2^3) (by dsimp only [D22,L0,M,a1,z1];ring)
  · exact leM (w0+w1+w2) (w0*W223+w1*W223+w2*W323+w2*w2*L0+r0*w0^2+2*r0*w0*w1+r0*w1^2+r1*w2^2+r3*w2^2) (by dsimp only [L0,M,W223,W323,a1,z2];ring)
  · exact le1 (W103+r0*w0+r0*w1+w2^2) (by dsimp only [M,W103,a1,z3];ring)
  · exact leM (w0+w1+w2+w3) (w2*W102+w0*C2+w1*C2+w2*w2*L0+r0*w0^2+2*r0*w0*w1+3*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2+r3*w2*w3) (by dsimp only [C2,L0,M,W102,a1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w2+r2*w1*w3+r2*w2^2+r2*w2*w3+r3*w1*w3) (by dsimp only [C13,M,a2];ring)
  · exact leM (w1+2*w2+w3) (w1*W101+2*r0*w0*w2+r0*w0*w3+2*r0*w2^2+r0*w2*w3+2*r1*w2^2+r1*w2*w3+r2*w1*w2+r2*w1*w3+r3*w1*w3+2*w2^3+w2^2*w3) (by dsimp only [M,W101,a2,z1];ring)
  · exact leM (w1+w2+w3) (w2*W323+w3*W323+w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w2+w1*w3^2) (by dsimp only [C13,M,W323,a2,z2];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w1) (w1*W103+sp*C1+r0*w0*w2+r0*w1*w2+r2*w1*w2+w1*w2^2) (by dsimp only [C1,M,W103,a2,sp,z3];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+2*w1*C13+sp*W303+3*r0*w0*w1+2*r0*w0*w2+3*r0*w1*w2+2*r0*w2^2+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W103,W303,a2,sp,z3];ring)
  · exact le1 (C1+r0*w0+r0*w3+w2^2) (by dsimp only [C1,M,a2,z4];ring)

include hr0 hr1 hr2 hw0 hw1 hw2 hw3 hW103_ hW203_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_sh_u3_B :
    let M : ℤ := w0+w1+w2+w3
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let Lb : ℤ := max 0 (max b1 b2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    (Lb + Lz ≤ (r2*w2+r1*w3)) := by
  intro M b1 b2 z1 z2 z3 z4 Lb Lz
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (r1*w3+r2*w2) (by ring)
  · exact le1 (r1*w3+w2^2) (by dsimp only [z1];ring)
  · exact le1 (W323+r1*w3) (by dsimp only [W323,z2];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W323+r0*w0*sp+r0*w0^2+w0*w1*w3) (by dsimp only [M,W323,sp,z3];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2) (w1*W103+w2*W303+r1*w1*sp+r1*w2*sp+r2*w1*w2) (by dsimp only [M,W103,W303,sp,z3];ring)
  · exact leM (w1+w2+w3) (w2*C12+r0*w0*w1+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w1*w3+r1*w3^2+r2*w2^2) (by dsimp only [C12,M,z4];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+r0*sp+r0*w0+r2*w2) (by dsimp only [M,W223,b1,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W203+r1*sp+r2*w2) (by dsimp only [M,W203,b1,sp];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (2) (W222+W323+2*r0*sp+2*r0*w0+w2^2) (by dsimp only [M,W222,W323,b1,sp,z1];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W203+r1*sp+w2^2) (by dsimp only [M,W203,b1,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+W323+r0*sp+r0*w0) (by dsimp only [M,W223,W323,b1,sp,z2];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W203+W323+r1*sp) (by dsimp only [M,W203,W323,b1,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W103+W323+r0*sp+r0*w0) (by dsimp only [M,W103,W323,b1,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W103+W303+r1*sp) (by dsimp only [M,W103,W303,b1,sp,z3];ring)
  · exact le1 (W323+C2+r0*w0+r0*w1) (by dsimp only [C2,M,W323,b1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+2*r2*w1*w2+r2*w2^2+r2*w2*w3) (by dsimp only [C12,M,b2];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,b2,z1];ring)
  · exact leM (w1+2*w3) (2*w3*W323+w1*C13+2*r0*w0*w3+2*r0*w3^2+2*r1*w3^2+r2*w1*w2+w1*w2*w3) (by dsimp only [C13,M,W323,b2,z2];ring)
  · exact le1 (W323+C1+r0*w0+r0*w2) (by dsimp only [C1,M,W323,b2,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,b2,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL3_ hW102_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_sh_u4_B (hB2_ : 0 ≤ w3-w2) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (2 * Lz + L1b ≤ (r2*w2+r1*w2) + (r2*w2+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L3 : ℤ := w3-r3; have hL3 : 0 ≤ L3 := hL3_; clear hL3_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let B2 : ℤ := w3-w2; have hB2 : 0 ≤ B2 := hB2_; clear hB2_
  refine two_mul_max5_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w2+w3) (w1*w1*L1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+2*r2*w1*w2+2*r2*w2^2+2*r2*w2*w3+r3*w1^2) (by dsimp only [L1,p1];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*r2*w1*w2+2*r2*w2^2+2*r2*w2*w3) (by dsimp only [C1,M,p2];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+2*r2*w2) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+2*r2*w2) (by dsimp only [M,W222,p3,sp];ring)
  · exact leM (w1+w2+w3) (w1*w1*L1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2+2*w1*w2^2+2*w2^3+2*w2^2*w3) (by dsimp only [L1,p1,z1];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*w1*w2^2+2*w2^3+2*w2^2*w3) (by dsimp only [C1,M,p2,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+2*w2^2) (by dsimp only [M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+2*w2^2) (by dsimp only [M,W222,p3,sp,z1];ring)
  · exact leM (w1+w2+w3) (2*w1*W323+2*w2*W323+2*w3*W323+w1*w1*L1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2) (by dsimp only [L1,W323,p1,z2];ring)
  · exact leM (w1+w2+w3) (2*w1*W323+2*w2*W323+2*w3*W323+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W323,p2,z2];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+2*W323+r1*sp) (by dsimp only [M,W202,W323,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+2*W323+r0*sp+r0*w0) (by dsimp only [M,W222,W323,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w3) (w3*W323+w2*w2*L3+r3*w1*B2+2*B2*W103+r3*w2*sp+w3*L1*sp+2*r0*w0*w2+r2*w1*w3) (by dsimp only [B2,L1,L3,M,W103,W323,p1,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2) (2*w1*W103+2*w2*W303+r1*w1*sp+r1*w2*sp+2*r2*w1*w2+w1^3+w1^2*w2) (by dsimp only [M,W103,W303,p1,sp,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w1) (w1*W103+w1*W323+sp*C1+r0*w0*w1+r0*w0*w2+2*r0*w1*w2+r2*w1*w2+w1*w2^2) (by dsimp only [C1,M,W103,W323,p2,sp,z3];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+3*w1*W323+2*w2*W323+2*w1*C13+sp*W303+6*r0*w0*w1+4*r0*w0*w2+6*r0*w1*w2+4*r0*w2^2+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W103,W303,W323,p2,sp,z3];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (2*W103+W323+r0*sp+r0*w0+w2^2) (by dsimp only [M,W103,W323,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (2*W103+W303+r1*sp+w2^2) (by dsimp only [M,W103,W303,p3,sp,z3];ring)
  · exact leM (w1+w2+w3) (w2*C2+w1*C12+w2*C12+r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+2*r0*w3^2+r1*w2^2+r1*w3^2+r2*w1*w2+2*r2*w2^2) (by dsimp only [C12,C2,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C12+w2*C12+2*r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+2*r0*w2*w3+3*r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,p2,z4];ring)
  · exact leM (w1+w2+w3) (2*w2*W102+w3*W223+w1*W323+2*w1*C2+w2*C2+r0*w0*w1+3*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+2*r2*w2^2+r3*w2*w3) (by dsimp only [C2,M,W102,W223,W323,p3,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW202_ hW212_ hW213_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_sh_sum_B :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b + L3b + 1 ≤ (r1*w1) + (r2*w2+r1*w2) + (r2*w2+r1*w3)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W212 : ℤ := (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW212 : 0 ≤ W212 := hW212_; clear hW212_
  let W213 : ℤ := (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW213 : 0 ≤ W213 := hW213_; clear hW213_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  refine max3_add_max3_add_max3_add_one_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact lt1 (W323+w1^2+w2^2) (by dsimp only [W323,p1,q1,s1];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact lt1 (W323+r0*sp+r0*w0+w1^2+w2^2) (by dsimp only [M,W323,p1,q1,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact lt1 (W303+r1*sp+w1^2+w2^2) (by dsimp only [M,W303,p1,q1,s2,sp];ring)
  · exact ltM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2+w1^3+w1^2*w2+w1^2*w3+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,p1,q1,s3];ring)
  · exact ltM (w0+w1+w2+w3) (w0*W323+w1*W323+w2*W323+w3*W323+w2*w2*L0+r0*w0^2+2*r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2+w0*w1^2+w1^3+w1^2*w2+w1^2*w3) (by dsimp only [L0,M,W323,p1,q2,s1];ring)
  · exact lt1 (W323+2*r0*w0+2*r0*w1+w1^2+w2^2) (by dsimp only [M,W323,p1,q2,s2];ring)
  · exact ltM (w1+w2+w3) (w2*C2+w1*C12+w2*C12+r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+2*r0*w3^2+r1*w2^2+r1*w3^2+r2*w1*w2+2*r2*w2^2+w1^3+w1^2*w2+w1^2*w3) (by dsimp only [C12,C2,M,p1,q2,s3];ring)
  · exact ltM (2*w1+w2) (w2*W303+2*w1*W323+w2*W323+2*w1*C13+2*r2*w1*w2+2*w1^3) (by dsimp only [C13,M,W303,W323,p1,q3,s1];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (2*w1+w2) (w2*W303+w1*W323+w3*W323+2*w1*C13+2*r0*w1*sp+r0*w2*sp+sp*W323+2*r0*w0*w1+r0*w0*w2+2*r2*w1*w2+2*w1^3) (by dsimp only [C13,M,W303,W323,p1,q3,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (w1+w2) (2*w1*W103+2*w2*W303+r1*w1*sp+r1*w2*sp+2*r2*w1*w2+2*w1^3+2*w1^2*w2) (by dsimp only [M,W103,W303,p1,q3,s2,sp];ring)
  · exact lt1 (W323+2*C1+w1^2+w2^2) (by dsimp only [C1,M,W323,p1,q3,s3];ring)
  · exact ltM (w0+w1+w2+w3) (w2*W223+w0*W323+w1*W323+w3*W323+w1*w1*L0+r0*w0^2+2*r0*w0*w2+2*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+r2*w1^2+r2*w2^2+r3*w1^2+w0*w2^2+w1*w2^2+w2^3) (by dsimp only [L0,M,W223,W323,p2,q1,s1];ring)
  · exact lt1 (W323+2*r0*w0+2*r0*w2+w1^2+w2^2) (by dsimp only [M,W323,p2,q1,s2];ring)
  · exact ltM (w1+w2+w3) (2*w1*C12+w2*w2*L1+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w3^2+2*r2*w1*w2+r2*w2^2+r3*w2^2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,L1,M,p2,q1,s3];ring)
  · exact lt1 (W323+2*r0*w0+2*r0*w3+w1^2+w2^2) (by dsimp only [M,W323,p2,q2,s1];ring)
  · exact lt1 (W323+3*r0*w0+r0*w1+r0*w2+r0*w3+w1^2+w2^2) (by dsimp only [M,W323,p2,q2,s2];ring)
  · exact ltM (w1+w2+w3) (w1*C12+w2*C12+2*r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+2*r0*w2*w3+3*r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2+w1^3+w1^2*w2+w1^2*w3+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,p2,q2,s3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact ltM (w1) (w1*W212+w1*W323+2*sp*C1+2*r0*w0*w2+2*r2*w1*w2+w1*w2^2) (by dsimp only [C1,M,W212,W323,p2,q3,s1,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact ltM (w1+w2) (w1*W213+w1*W323+w2*W323+w1*C13+sp*W303+2*r0*w0*w1+r0*w0*w2+r0*w2^2+r0*w2*w3+2*r2*w1*w2+w1^3+w1^2*w2) (by dsimp only [C13,M,W213,W303,W323,p2,q3,s1,sp];ring)
  · exact ltM (2*w1+w2) (w2*W303+2*w1*W323+w2*W323+2*w1*C13+4*r0*w0*w1+2*r0*w0*w2+4*r0*w1*w2+2*r0*w2^2+2*r2*w1*w2+2*w1^3) (by dsimp only [C13,M,W303,W323,p2,q3,s2];ring)
  · exact ltM (w1+w2+w3) (w1*W101+w2*W323+w3*W323+w1*C12+w1*C13+3*r0*w0*w2+3*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+3*r2*w1*w2+r2*w1*w3+r3*w1*w3+w1*w2^2+w1*w3^2+w2^3+w2^2*w3) (by dsimp only [C12,C13,M,W101,W323,p2,q3,s3];ring)
  · exact lt1 (W202+W323+w2^2) (by dsimp only [M,W202,W323,p3,q1,s1];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact lt1 (W202+W323+r0*sp+r0*w0+w2^2) (by dsimp only [M,W202,W323,p3,q1,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact lt1 (W202+W303+r1*sp+w2^2) (by dsimp only [M,W202,W303,p3,q1,s2,sp];ring)
  · exact lt1 (W323+2*C2+w1^2+w2^2) (by dsimp only [C2,M,W323,p3,q1,s3];ring)
  · exact ltM (w0+w1+w2+w3) (w0*W202+w1*W202+w2*W202+w3*W202+w0*W323+w1*W323+w2*W323+w3*W323+w2*w2*L0+r0*w0^2+2*r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2) (by dsimp only [L0,M,W202,W323,p3,q2,s1];ring)
  · exact lt1 (W202+W323+2*r0*w0+2*r0*w1+w2^2) (by dsimp only [M,W202,W323,p3,q2,s2];ring)
  · exact ltM (2*w1+2*w2+2*w3) (w1*W101+2*w2*W102+w1*W202+2*w3*W202+2*w2*C2+2*w2*C12+4*r0*w0*w1+4*r0*w0*w3+2*r0*w1^2+4*r0*w1*w3+4*r0*w3^2+2*r1*w2^2+2*r1*w3^2+4*r2*w2^2+w1^3+2*w1^2*w2) (by dsimp only [C12,C2,M,W101,W102,W202,p3,q2,s3];ring)
  · exact lt1 (2*W103+W323+w1^2+w2^2) (by dsimp only [M,W103,W323,p3,q3,s1];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact lt1 (2*W103+W323+r0*sp+r0*w0+w1^2+w2^2) (by dsimp only [M,W103,W323,p3,q3,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact lt1 (2*W103+W303+r1*sp+w1^2+w2^2) (by dsimp only [M,W103,W303,p3,q3,s2,sp];ring)
  · exact lt1 (W101+W323+2*r0*w0+w1^2+w2^2) (by dsimp only [M,W101,W323,p3,q3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW203_ hW303_ hW313_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_b1_u1_B :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b + Lb ≤ (w1*w2) + (r2*w2+r1*w3)) ∧ (L3b + La ≤ (w1*w3) + (r2*w2+r1*w2)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W313 : ℤ := w3*(r0+w3)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW313 : 0 ≤ W313 := hW313_; clear hW313_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w2+w3) (w2*w2*L1+r1*w3^2+r2*w2^2+r3*w2^2+w1*w2*w3) (by dsimp only [L1,q1];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W323+C2+r0*sp) (by dsimp only [C2,M,W323,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W203+r1*sp+w1*w2+w2^2) (by dsimp only [M,W203,b1,q1,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w1*w2+r0*w2^2+r0*w2*w3+r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,b2,q1];ring)
    · exact leM (w1+w2+w3) (w2*C12+r0*w0*w1+r0*w0*w3+r0*w1^2+r0*w1*w2+2*r0*w1*w3+r0*w3^2+r1*w1*w3+r1*w3^2+r2*w2^2) (by dsimp only [C12,M,q2];ring)
    · exact le1 (W323+C2+r0*w0+2*r0*w1) (by dsimp only [C2,M,W323,b1,q2];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1^2+r0*w1*w2+2*r0*w1*w3+r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,b2,q2];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W323+w0*C1+r0*w0*sp+w0*w1*w3) (by dsimp only [C1,M,W323,q3,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2) (w1*W101+w2*W303+r1*w1*sp+r1*w2*sp+2*r2*w1*w2) (by dsimp only [M,W101,W303,q3,sp];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W323+C13+r0*sp+r0*w0) (by dsimp only [C13,M,W323,b1,q3,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+C13+r1*sp) (by dsimp only [C13,M,W303,b1,q3,sp];ring)
    · exact le1 (W323+2*C1+r0*w2) (by dsimp only [C1,M,W323,b2,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w1+w2) (w1*W113+w2*W313+r2*w1*w2) (by dsimp only [W113,W313,s1];ring)
    · exact leM (w1+w2+w3) (w2*W102+w1*W103+w3*W103+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2) (by dsimp only [M,W102,W103,a1,s1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1) (w1*W113+sp*C1+r0*w0*w2+r2*w1*w2+w1*w2^2) (by dsimp only [C1,M,W113,a2,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W113+w2*W303+2*w1*C13+sp*W303+2*r0*w0*w1+r0*w1*w3+2*r0*w2*w3+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W113,W303,a2,s1,sp];ring)
    · exact leM (w1+w2) (w1*W103+w2*W303+r0*w1^2+r0*w1*w2+r2*w1*w2) (by dsimp only [M,W103,W303,s2];ring)
    · exact le1 (W103+r0*w0+2*r0*w1+w2^2) (by dsimp only [M,W103,a1,s2];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W103+r3*w0*sp+w0*L1*sp+r0*w0^2+2*r0*w0*w2+r2*w0*w1+w0*w2^2) (by dsimp only [L1,M,W103,a2,s2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+2*w1*C13+sp*W303+3*r0*w0*w1+2*r0*w0*w2+3*r0*w1^2+5*r0*w1*w2+2*r0*w2^2+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W103,W303,a2,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*C12+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w1*w2+r1*w2^2+r2*w1*w2+r2*w1*w3+r2*w2^2+r3*w1*w3) (by dsimp only [C12,M,W101,s3];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*W102+w2*C12+r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w1*w3+r2*w2^2+r3*w1*w3+r3*w2*w3) (by dsimp only [C12,M,W101,W102,a1,s3];ring)
    · exact le1 (2*C1+r0*w3+w2^2) (by dsimp only [C1,M,a2,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW303_ hW313_ hW323_ hC1_ hC2_ hC12_ hC13_ hD12_ in
private theorem w4_b1_u2_B :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b ≤ 2*(w1*w2) + (r2*w2+r1*w3)) ∧ (L1b + L3b ≤ 2*(w1*w3) + (r2*w2+r1*w2)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W313 : ℤ := w3*(r0+w3)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW313 : 0 ≤ W313 := hW313_; clear hW313_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D12 : ℤ := r1*w1+w2*(w2+w3-r1-r2); have hD12 : 0 ≤ D12 := hD12_; clear hD12_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w1+w2+w3) (w1*w1*L1+2*w1*w2*L1+w2*w2*L1+r1*w3^2+r2*w1^2+2*r2*w1*w2+r2*w2^2+r3*w1^2+2*r3*w1*w2+r3*w2^2) (by dsimp only [L1,p1,q1];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+2*r0*w1^2+2*r0*w1*w2+2*r0*w1*w3+r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,p1,q2];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w1+w2) (w1*W101+w1*W323+w2*W323+r0*w2*sp+w1*L1*sp+r0*w0*w2+r2*w1^2+2*r2*w1*w2+r3*w1^2+r3*w1*w2) (by dsimp only [L1,M,W101,W323,p1,q3,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2) (w1*W101+w2*W303+r1*w1*sp+r1*w2*sp+2*r2*w1*w2+w1^3+2*w1^2*w2+w1*w2^2) (by dsimp only [M,W101,W303,p1,q3,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+2*r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,p2,q1];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1^2+2*r0*w1*w2+2*r0*w1*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,p2,q2];ring)
    · exact le1 (W323+2*C1+2*r0*w2) (by dsimp only [C1,M,W323,p2,q3];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W323+w0*C2+w0*w2*L1+r0*w0*sp+r3*w0*w2) (by dsimp only [C2,L1,M,W323,p3,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w1+2*w2+2*w3) (2*w2*W101+w1*W202+2*w3*W202+w2*D12+w2*w2*L1+r1*w1*sp+2*r1*w3*sp+4*r0*w1*w2+2*r2*w2^2+r3*w2^2) (by dsimp only [D12,L1,M,W101,W202,p3,q1,sp];ring)
    · exact le1 (W323+2*C2+2*r0*w1) (by dsimp only [C2,M,W323,p3,q2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w1*W102+w2*W102+w2*W103+2*w3*W103+r0*w1^2+2*r0*w1*w2+r0*w2^2+r1*w3^2+2*r2*w1*w2+r2*w2^2) (by dsimp only [M,W101,W102,W103,p3,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W113+r3*w0*sp+w0*L1*sp+r2*w0*w1+w0*w2^2) (by dsimp only [L1,W113,p1,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2) (2*w1*W113+sp*W313+2*r2*w1*w2+w1^3+w1^2*w2) (by dsimp only [W113,W313,p1,s1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W103+r3*w0*sp+w0*L1*sp+r0*w0*w1+r0*w0*w2+r2*w0*w1+w0*w2^2) (by dsimp only [L1,M,W103,p1,s2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+2*w1*C13+sp*W303+6*r0*w1^2+4*r0*w1*w2+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W103,W303,p1,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*W101+w3*C1+w2*C12+w1*w1*L1+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w1^2+r2*w1*w2+r2*w1*w3+r2*w2^2+r3*w1^2+r3*w1*w3) (by dsimp only [C1,C12,L1,M,W101,p1,s3];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1) (w1*W113+sp*C1+r0*w0*w2+r0*w1*w3+r2*w1*w2+w1*w2^2) (by dsimp only [C1,M,W113,p2,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W113+w2*W303+2*w1*C13+sp*W303+2*r0*w0*w1+4*r0*w1*w3+4*r0*w2*w3+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W113,W303,p2,s1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W113+r3*w0*sp+w0*L1*sp+2*r0*w0^2+2*r0*w0*w2+r2*w0*w1+w0*w2^2) (by dsimp only [L1,M,W113,p2,s2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W113+w2*W303+2*w1*C13+sp*W303+5*r0*w0*w1+2*r0*w0*w2+3*r0*w1^2+5*r0*w1*w2+r0*w1*w3+2*r0*w2^2+2*r0*w2*w3+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W113,W303,p2,s2,sp];ring)
    · exact le1 (2*C1+2*r0*w3+w2^2) (by dsimp only [C1,M,p2,s3];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W103+w0*W113+r0*w0*sp+w0*w2^2) (by dsimp only [M,W103,W113,p3,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w2*W102+2*w1*W103+4*w1*W113+w1*W202+w2*W313+sp*W313+2*r0*w1^2+2*r2*w1*w2) (by dsimp only [M,W102,W103,W113,W202,W313,p3,s1,sp];ring)
    · exact le1 (2*W103+2*r0*w1+w2^2) (by dsimp only [M,W103,p3,s2];ring)
    · exact leM (w0+w1+w2+w3) (w0*W101+w1*W101+w2*W101+w3*W101+w2*w2*L0+r0*w0^2+2*r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2) (by dsimp only [L0,M,W101,p3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW111_ hW202_ hW203_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_b1_u3_B :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (w1*w2) + (r2*w2+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w3) (w1*w1*L1+r1*w3^2+r2*w1^2+r2*w1*w2+r2*w2*w3+r3*w1^2+w1*w2*w3) (by dsimp only [L1,p1];ring)
  · exact leM (w1+w3) (w1*w1*L1+r1*w3^2+r2*w1^2+r3*w1^2+w1*w2^2+w1*w2*w3+w2^2*w3) (by dsimp only [L1,p1,z1];ring)
  · exact leM (w1+w2+2*w3) (w1*W111+w2*W323+2*w3*W323+r1*w2*w3+2*r1*w3^2+2*r2*w1*w2) (by dsimp only [W111,W323,p1,z2];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W323+w0*C1+r0*w0*sp) (by dsimp only [C1,M,W323,p1,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (2*w1+2*w2) (w1*W101+w1*W303+2*w2*W303+2*r1*w1*sp+2*r1*w2*sp+2*r2*w1*w2+w1^3+2*w1^2*w2+w1*w2^2) (by dsimp only [M,W101,W303,p1,sp,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w1^2+r0*w1*w2+r0*w1*w3+r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w1*w2+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+2*r2*w1*w2+r2*w2^2+r2*w2*w3) (by dsimp only [C12,M,p2];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w1*w2+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,p2,z1];ring)
  · exact leM (w1+2*w3) (2*w3*W323+w1*C13+2*r0*w0*w3+r0*w1*w2+2*r0*w2*w3+2*r0*w3^2+2*r1*w3^2+r2*w1*w2+w1*w2*w3) (by dsimp only [C13,M,W323,p2,z2];ring)
  · exact le1 (W323+C1+r0*w0+2*r0*w2) (by dsimp only [C1,M,W323,p2,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w2+r0*w1*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+C2+r0*sp+r2*w2) (by dsimp only [C2,M,W223,p3,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+r2*w2+w1*w2) (by dsimp only [M,W202,p3,sp];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (2) (W222+W323+2*C2+2*r0*sp+w2^2) (by dsimp only [C2,M,W222,W323,p3,sp,z1];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+w1*w2+w2^2) (by dsimp only [M,W202,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+W323+C2+r0*sp) (by dsimp only [C2,M,W223,W323,p3,sp,z2];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+W323+r1*sp+w1*w2) (by dsimp only [M,W202,W323,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W102+W323+r0*sp+r0*w0) (by dsimp only [M,W102,W323,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W103+W203+r1*sp+w1*w2+w2^2) (by dsimp only [M,W103,W203,p3,sp,z3];ring)
  · exact le1 (W323+2*C2+r0*w1) (by dsimp only [C2,M,W323,p3,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW111_ hW113_ hW223_ hW303_ hW323_ hC1_ hC2_ hC13_ hD22_ in
private theorem w4_b1_u4_B :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (w1*w3) + (r2*w2+r1*w2)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w2) (w1*w1*L1+r1*w2^2+r2*w1^2+r2*w1*w2+r2*w2^2+r3*w1^2+w1*w2*w3) (by dsimp only [L1,p1];ring)
  · exact leM (w1+2*w2+w3) (w1*W111+2*r1*w2^2+r1*w2*w3+r2*w1*w2+r2*w1*w3+r3*w1*w3+2*w2^3+w2^2*w3) (by dsimp only [W111,p1,z1];ring)
  · exact leM (w1+w2+w3) (w1*W113+w2*W323+w3*W323+w1*w1*L1+r1*w2^2+r1*w2*w3+r2*w1^2+r2*w1*w2+r3*w1^2+w1*w3^2) (by dsimp only [L1,W113,W323,p1,z2];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W103+r3*w0*sp+w0*L1*sp+r0*w0*w2+r2*w0*w1+w0*w2^2) (by dsimp only [L1,M,W103,p1,sp,z3];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+2*w1*C13+sp*W303+3*r0*w1^2+2*r0*w1*w2+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W103,W303,p1,sp,z3];ring)
  · exact leM (w1+w2+w3) (w1*W101+w2*C2+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w1*w2+r2*w1*w3+r2*w2^2+r3*w1*w3) (by dsimp only [C2,M,W101,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C13+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r2*w1*w2+r2*w1*w3+r2*w2^2+r2*w2*w3+r3*w1*w3) (by dsimp only [C13,M,p2];ring)
  · exact leM (w1+2*w2+w3) (w1*W101+2*r0*w0*w2+r0*w0*w3+r0*w1*w3+2*r0*w2^2+3*r0*w2*w3+r0*w3^2+2*r1*w2^2+r1*w2*w3+r2*w1*w2+r2*w1*w3+r3*w1*w3+2*w2^3+w2^2*w3) (by dsimp only [M,W101,p2,z1];ring)
  · exact leM (w1+w2+w3) (w2*W323+w3*W323+w1*C13+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r2*w1*w2+w1*w3^2) (by dsimp only [C13,M,W323,p2,z2];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w1) (w1*W103+sp*C1+r0*w0*w2+r0*w1*w2+r0*w1*w3+r2*w1*w2+w1*w2^2) (by dsimp only [C1,M,W103,p2,sp,z3];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (3*w1+2*w2) (2*w1*W113+w2*W303+2*w1*C13+sp*W303+5*r0*w0*w1+2*r0*w0*w2+3*r0*w1*w2+r0*w1*w3+2*r0*w2^2+2*r0*w2*w3+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W113,W303,p2,sp,z3];ring)
  · exact le1 (C1+r0*w0+2*r0*w3+w2^2) (by dsimp only [C1,M,p2,z4];ring)
  · exact leM (w1+w2+w3) (w2*W102+w3*W102+w1*W113+r0*w0*w1+r0*w1^2+r1*w2^2+r1*w2*w3+r2*w2^2+r2*w2*w3) (by dsimp only [M,W102,W113,p3];ring)
  · exact leM (w1+w2) (w2*W102+w1*W103+w1*D22+r0*w1^2+r1*w2^2+w2^3) (by dsimp only [D22,M,W102,W103,p3,z1];ring)
  · exact leM (w1+w2) (w2*W102+w1*W103+w1*W223+w2*W323+r0*w1^2+r1*w2^2) (by dsimp only [M,W102,W103,W223,W323,p3,z2];ring)
  · exact le1 (2*W103+r0*w1+w2^2) (by dsimp only [M,W103,p3,z3];ring)
  · exact leM (w0+w1+w2+w3) (w0*W102+w1*W102+w2*W102+w3*W102+w2*w2*L0+r0*w0^2+2*r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w2^2+r3*w2^2) (by dsimp only [L0,M,W102,p3,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW101_ hW102_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC12_ hC13_ in
private theorem w4_b2_u1_B (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b + Lb ≤ (r1*w2) + (r2*w2+r1*w3)) ∧ (L3b + La ≤ (r1*w3) + (r2*w2+r1*w2)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (r1*w3+w2^2) (by dsimp only [q1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact leM (2) (W222+W323+2*r0*sp+2*r0*w0+w2^2) (by dsimp only [M,W222,W323,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (2) (W202+W303+2*r1*sp+w2^2) (by dsimp only [M,W202,W303,b1,q1,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,b2,q1];ring)
    · exact leM (w0+w1+w2+w3) (w2*w2*L0+r0*w0^2+2*r0*w0*w1+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w0*w3+r1*w1*w3+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w2^2+r3*w2^2) (by dsimp only [L0,M,q2];ring)
    · exact leM (2*w0+2*w1+w2) (w0*W222+w1*W222+w0*W323+w1*W323+w2*W323+w2*w2*L0+4*r0*w0^2+8*r0*w0*w1+4*r0*w1^2+r1*w2^2+r3*w2^2) (by dsimp only [L0,M,W222,W323,b1,q2];ring)
    · exact leM (2*w1+w2+2*w3) (w1*C12+w2*C12+w1*w1*R1+3*r0*w0*w1+r0*w0*w2+4*r0*w0*w3+r0*w1^2+4*r0*w1*w3+4*r0*w3^2+r1*w1*w2+r1*w2^2+r1*w2*w3+2*r1*w3^2+r2*w1*w2+r2*w2^2+w1^2*w3+w2^2*w3) (by dsimp only [C12,M,R1,b2,q2];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1) (w2*W103+sp*C13+r1*w1*w3+r2*w1*w2+w1*w2^2) (by dsimp only [C13,M,W103,q3,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (3*w1+2*w2) (2*w1*W103+w2*W303+2*w1*C13+sp*W303+3*r1*w1*w3+2*r1*w2*w3+4*r2*w1*w2+w1^3) (by dsimp only [C13,M,W103,W303,q3,sp];ring)
    · exact leM (w1+w2) (2*w1*W103+w2*W103+w2*W303+w1*w1*R1+w1*w2*R1+r1*w1*w3+r1*w2*w3+r2*w1*w2) (by dsimp only [M,R1,W103,W303,b1,q3];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*W323+w3*W323+w1*C13+2*r0*w0*w2+2*r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+2*r2*w1*w2+r2*w1*w3+r3*w1*w3+w1*w3^2) (by dsimp only [C13,M,W101,W323,b2,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W323+r1*w2) (by dsimp only [W323,s1];ring)
    · exact leM (w0+w1+w2) (w0*W223+w1*W223+w2*W323+w2*w2*L0+r0*w0^2+2*r0*w0*w1+r0*w1^2+r1*w2^2+r3*w2^2) (by dsimp only [L0,M,W223,W323,a1,s1];ring)
    · exact leM (w1+w2+w3) (w2*W323+w3*W323+w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w2+w1*w3^2) (by dsimp only [C13,M,W323,a2,s1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W323+r0*sp+r0*w0+r0*w2+r1*w2) (by dsimp only [M,W323,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+r1*sp) (by dsimp only [M,W303,s2,sp];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact leM (2) (W222+W323+2*r0*sp+4*r0*w0+2*r0*w1+w2^2) (by dsimp only [M,W222,W323,a1,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (2) (W202+W303+2*r1*sp+2*r0*w0+2*r0*w1+w2^2) (by dsimp only [M,W202,W303,a1,s2,sp];ring)
    · exact leM (w1+w2) (w1*W103+w2*W303+w1*w1*R1+w1*w2*R1+r0*w0*w1+r0*w0*w2+r0*w1*w2+r0*w2^2+r1*w1*w3+r1*w2*w3+r2*w1*w2) (by dsimp only [M,R1,W103,W303,a2,s2];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w3^2+r1*w1*w2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w2+r2*w2^2) (by dsimp only [C12,M,s3];ring)
    · exact leM (w1+w2+w3) (w2*W102+w1*C12+w2*C12+r0*w0*w1+2*r0*w0*w3+r0*w1^2+r0*w1*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w2^2+r3*w2*w3) (by dsimp only [C12,M,W102,a1,s3];ring)
    · exact leM (w1+w2+w3) (w1*W101+w1*C12+2*r0*w0*w2+2*r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+2*r2*w1*w2+r2*w1*w3+r3*w1*w3+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,W101,a2,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW103_ hW202_ hW222_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ hD02_ in
private theorem w4_b2_u2_B (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b ≤ 2*(r1*w2) + (r2*w2+r1*w3)) ∧ (L1b + L3b ≤ 2*(r1*w3) + (r2*w2+r1*w2)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (w1*R1+r1*w2+r1*w3+w2^2) (by dsimp only [R1,p1,q1];ring)
    · exact leM (w1+w2+w3) (w2*C2+w1*w1*R1+r0*w0*w1+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+2*r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w2^2+w1^2*w2+w1^2*w3) (by dsimp only [C2,M,R1,p1,q2];ring)
    · exact leM (2*w1+w2) (w2*W303+2*w1*C13+2*w1*w1*R1+r1*w1*w2+2*r1*w1*w3+r1*w2^2+r1*w2*w3+2*r2*w1*w2) (by dsimp only [C13,M,R1,W303,p1,q3];ring)
    · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C1,M,p2,q1];ring)
    · exact le1 (w1*R1+2*r0*w0+2*r0*w3+r1*w2+r1*w3+w2^2) (by dsimp only [M,R1,p2,q2];ring)
    · exact leM (w1+w2+w3) (w2*W323+w3*W323+2*w1*C13+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2^2+2*r0*w2*w3+2*r1*w2^2+2*r1*w2*w3+r2*w1*w2+r2*w1*w3+r3*w1*w3+w1*w3^2) (by dsimp only [C13,M,W323,p2,q3];ring)
    · by_cases hs : 0 ≤ w2 + w3 - w1
      · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
        exact le1 (W202+r1*sp+w2^2) (by dsimp only [M,W202,p3,q1,sp];ring)
      · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
        exact le1 (W222+r0*sp+r0*w0+w2^2) (by dsimp only [M,W222,p3,q1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W222+2*r0*sp+2*r0*w0+w2^2) (by dsimp only [M,W222,p3,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W323+2*D02+2*r1*sp) (by dsimp only [D02,M,W323,p3,q2,sp];ring)
    · exact le1 (2*W103+w1*R1+r1*w2+r1*w3+w2^2) (by dsimp only [M,R1,W103,p3,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W323+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W323,p1,s1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W323+w1*R1+r0*sp+r0*w0+r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W323,p1,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+w1*R1+r1*sp+r1*w3) (by dsimp only [M,R1,W303,p1,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+w1*w1*R1+r0*w0*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+2*r1*w3^2+r2*w1*w2+r2*w2^2+w1^2*w2+w1^2*w3) (by dsimp only [C12,M,R1,p1,s3];ring)
    · exact leM (w1+w2+w3) (w1*W323+w2*W323+w3*W323+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W323,p2,s1];ring)
    · exact le1 (W323+w1*R1+2*r0*w0+2*r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W323,p2,s2];ring)
    · exact leM (w1+w2+w3) (2*w1*C12+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2*w3+2*r0*w3^2+2*r1*w2*w3+2*r1*w3^2+2*r2*w1*w2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,p2,s3];ring)
    · by_cases hs : 0 ≤ w2 + w3 - w1
      · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
        exact le1 (W202+W323+r1*sp) (by dsimp only [M,W202,W323,p3,s1,sp];ring)
      · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
        exact le1 (W222+W323+r0*sp+r0*w0) (by dsimp only [M,W222,W323,p3,s1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W222+W323+2*r0*sp+2*r0*w0) (by dsimp only [M,W222,W323,p3,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W202+W303+2*r1*sp) (by dsimp only [M,W202,W303,p3,s2,sp];ring)
    · exact le1 (W323+2*C2+w1*R1+r1*w2+r1*w3) (by dsimp only [C2,M,R1,W323,p3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_b2_u3_B (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (r1*w2) + (r2*w2+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (w1*R1+r1*w2+r1*w3+r2*w2) (by dsimp only [R1,p1];ring)
  · exact le1 (w1*R1+r1*w2+r1*w3+w2^2) (by dsimp only [R1,p1,z1];ring)
  · exact le1 (W323+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W323,p1,z2];ring)
  · exact leM (w1+w2) (w1*W103+w2*W303+w1*w1*R1+w1*w2*R1+r1*w1*w3+r1*w2*w3+r2*w1*w2) (by dsimp only [M,R1,W103,W303,p1,z3];ring)
  · exact leM (w1+w2+w3) (w2*C12+w1*w1*L1+r0*w0*w1+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1^2+r2*w2^2+r3*w1^2) (by dsimp only [C12,L1,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1*w2+r2*w2^2+r2*w2*w3) (by dsimp only [C1,M,p2];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C1,M,p2,z1];ring)
  · exact leM (w1+w2+w3) (w1*W323+w2*W323+w3*W323+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W323,p2,z2];ring)
  · exact leM (w1+w2+w3) (w2*W323+w3*W323+w1*C13+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w2+w1*w3^2) (by dsimp only [C13,M,W323,p2,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w3+2*r0*w2*w3+2*r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+r2*w2) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact leM (2) (W222+W323+2*r0*sp+2*r0*w0+w2^2+2*w2*w3) (by dsimp only [M,W222,W323,p3,sp];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+w2^2) (by dsimp only [M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+w2^2) (by dsimp only [M,W222,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+W323+r1*sp) (by dsimp only [M,W202,W323,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+W323+r0*sp+r0*w0) (by dsimp only [M,W222,W323,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (2) (2*W103+W222+W323+2*r0*sp+2*r0*w0+w2^2) (by dsimp only [M,W103,W222,W323,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (2) (2*W103+W202+W303+2*r1*sp+w2^2) (by dsimp only [M,W103,W202,W303,p3,sp,z3];ring)
  · exact leM (2*w0+w1+w2) (2*w0*W223+w1*W223+w2*W323+2*w0*C2+w1*C2+2*w2*w2*L0+2*r0*w0^2+3*r0*w0*w1+r0*w1^2+r1*w2^2+2*r3*w2^2) (by dsimp only [C2,L0,M,W223,W323,p3,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ in
private theorem w4_b2_u4_B (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (r1*w3) + (r2*w2+r1*w2)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L0 : ℤ := w0+w1+w2+w3-r0-r1-r2-r3; have hL0 : 0 ≤ L0 := hL0_; clear hL0_
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (w1*R1+r1*w2+r1*w3+r2*w2) (by dsimp only [R1,p1];ring)
  · exact le1 (w1*R1+r1*w2+r1*w3+w2^2) (by dsimp only [R1,p1,z1];ring)
  · exact le1 (W323+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W323,p1,z2];ring)
  · exact leM (w1+w2) (w1*W103+w2*W303+w1*w1*R1+w1*w2*R1+r1*w1*w3+r1*w2*w3+r2*w1*w2) (by dsimp only [M,R1,W103,W303,p1,z3];ring)
  · exact leM (w1+w2+w3) (w2*C12+w1*w1*L1+r0*w0*w1+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1^2+r2*w2^2+r3*w1^2) (by dsimp only [C12,L1,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1*w2+r2*w2^2+r2*w2*w3) (by dsimp only [C1,M,p2];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C1,M,p2,z1];ring)
  · exact leM (w1+w2+w3) (w1*W323+w2*W323+w3*W323+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W323,p2,z2];ring)
  · exact leM (w1+w2+w3) (w2*W323+w3*W323+w1*C13+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w2+w1*w3^2) (by dsimp only [C13,M,W323,p2,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w3+2*r0*w2*w3+2*r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+w1*w2^2+w2^3+w2^2*w3) (by dsimp only [C12,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+r2*w2) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact leM (2) (W222+W323+2*r0*sp+2*r0*w0+w2^2+2*w2*w3) (by dsimp only [M,W222,W323,p3,sp];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+w2^2) (by dsimp only [M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+w2^2) (by dsimp only [M,W222,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+W323+r1*sp) (by dsimp only [M,W202,W323,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+W323+r0*sp+r0*w0) (by dsimp only [M,W222,W323,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (2) (2*W103+W222+W323+2*r0*sp+2*r0*w0+w2^2) (by dsimp only [M,W103,W222,W323,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (2) (2*W103+W202+W303+2*r1*sp+w2^2) (by dsimp only [M,W103,W202,W303,p3,sp,z3];ring)
  · exact leM (2*w0+w1+w2) (2*w0*W223+w1*W223+w2*W323+2*w0*C2+w1*C2+2*w2*w2*L0+2*r0*w0^2+3*r0*w0*w1+r0*w1^2+r1*w2^2+2*r3*w2^2) (by dsimp only [C2,L0,M,W223,W323,p3,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW202_ hW203_ hW213_ hW303_ hW313_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_ hD22_ in
private theorem w4_sh_u1_C (hC2c_ : 0 ≤ w2-w3) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b ≤ (r2*w3+r1*w2)) ∧ (L3b ≤ (r2*w3+r1*w3)) ∧ (2 * La + L3b ≤ (r1*w1) + (r2*w3+r1*w2)) ∧ (2 * Lb + L2b ≤ (r1*w1) + (r2*w3+r1*w3)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W213 : ℤ := (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW213 : 0 ≤ W213 := hW213_; clear hW213_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W313 : ℤ := w3*(r0+w3)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW313 : 0 ≤ W313 := hW313_; clear hW313_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D12 : ℤ := r1*w1+w2*(w2+w3-r1-r2); have hD12 : 0 ≤ D12 := hD12_; clear hD12_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    refine max3_le ?_ ?_ ?_
    · exact leM (w2+w3) (w2*D22+r2*w3^2) (by dsimp only [D22,q1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w2+w3) (w2*D22+r0*w2*sp+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2) (by dsimp only [D22,M,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w2*D02+r1*w2*sp+r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2) (by dsimp only [D02,M,q2,sp];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r0*w2*C2c+r1*w2*C2c+r0*w0*w2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,q3];ring)
  ·
    refine max3_le ?_ ?_ ?_
    · exact le1 (W333) (by dsimp only [W333,s1];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W333+r0*sp+r0*w0) (by dsimp only [M,W333,s2,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+r1*sp+r2*sp+r2*w1) (by dsimp only [M,W303,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,s3];ring)
  ·
    refine two_mul_max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W333+r1*sp+r1*w1) (by dsimp only [W333,s1,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W313+r2*sp) (by dsimp only [W313,s1,sp];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W333+r0*sp+r1*sp+r0*w0+r0*w1+r1*w1) (by dsimp only [M,W333,s2,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+r2*sp) (by dsimp only [M,W303,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w3^2+r1*w1^2+2*r1*w1*w2+r1*w2^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,s3];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w2+w3) (w2*W202+w3*W202+w2*D22+r0*w2*sp+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2) (by dsimp only [D22,M,W202,a1,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (2*w2*W202+w3*W213+r1*w2*sp+2*r0*w0*w3+2*r0*w1*w3+r2*w3^2+r3*w2*w3) (by dsimp only [M,W202,W213,a1,s1,sp];ring)
    · exact leM (w2+w3) (w2*W202+w3*W202+w2*D22+2*r0*w0*w2+2*r0*w0*w3+2*r0*w1*w2+2*r0*w1*w3+r2*w3^2) (by dsimp only [D22,M,W202,a1,s2];ring)
    · exact leM (w1+w2+w3) (w2*W102+w2*W202+w1*C2+w2*C2+w1*C12+w1*D02+3*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w1*w3+r2*w3^2+2*r3*w2*w3) (by dsimp only [C12,C2,D02,M,W102,W202,a1,s3];ring)
    · exact leM (w1+w2+w3) (w2*W333+w3*W333+2*w1*C13+r1*w2*C2c+r1*w3*C2c+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2^2+2*r0*w2*w3+r1*w1^2+2*r2*w1*w3+r3*w1*w3+w1*w3^2) (by dsimp only [C13,C2c,M,W333,a2,s1];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (2*w1+w2) (w2*W333+2*w1*C13+r0*w2*sp+r1*w2*sp+4*r0*w0*w1+3*r0*w0*w2+5*r0*w1*w2+2*r0*w2^2+r1*w1*w2+2*r2*w1*w3+2*w1^3) (by dsimp only [C13,M,W333,a2,s2,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (2*w1+w2) (w2*W303+2*w1*C13+r2*w2*sp+4*r0*w0*w1+2*r0*w0*w2+4*r0*w1*w2+2*r0*w2^2+2*r2*w1*w3+2*w1^3) (by dsimp only [C13,M,W303,a2,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*W101+w1*C1+w2*C12+w1*C13+2*r0*w0*w2+3*r0*w0*w3+2*r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+r1*w2^2+3*r2*w1*w3+r2*w3^2+2*r3*w1*w3) (by dsimp only [C1,C12,C13,M,W101,a2,s3];ring)
  ·
    refine two_mul_max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w2+w3) (w2*D12+r1*w1*w3+r1*w3^2+r2*w3^2) (by dsimp only [D12,q1];ring)
    · exact leM (w2+w3) (w2*D02+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w1*w3+r1*w3^2+r2*w3^2) (by dsimp only [D02,M,q2];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r0*w2*C2c+r0*w0*w2+r1*w1^2+r1*w1*w3+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,q3];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W202+W333+r0*sp+r0*w0) (by dsimp only [M,W202,W333,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (2*W203+r1*sp+r2*sp+r2*w1+w2^2) (by dsimp only [M,W203,b1,q1,sp];ring)
    · exact le1 (W202+W333+2*r0*w0+2*r0*w1) (by dsimp only [M,W202,W333,b1,q2];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (2*W103+W333+r0*sp+r0*w0+w1^2) (by dsimp only [M,W103,W333,b1,q3,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (2*W103+W303+r1*sp+r2*sp+r2*w1+w1^2) (by dsimp only [M,W103,W303,b1,q3,sp];ring)
    · exact leM (w1+w2+w3) (w1*C1+w1*C12+w2*C12+r0*w0*w2+2*r0*w0*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C1,C12,M,b2,q1];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+2*r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+2*r0*w2*w3+3*r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2+w1^3+w1^2*w2+w1^2*w3) (by dsimp only [C12,M,b2,q2];ring)
    · exact leM (w1+w2+w3) (2*w1*W101+w2*W333+w3*W333+w1*C1+3*r0*w0*w2+3*r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w1^2+2*r2*w1*w2+2*r2*w1*w3+r3*w1*w3+w1*w3^2) (by dsimp only [C1,M,W101,W333,b2,q3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW202_ hW222_ hW303_ hW333_ hC1_ hC2_ hC13_ hD02_ hD22_ in
private theorem w4_sh_u2_C (hC2c_ : 0 ≤ w2-w3) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    (La + Lz ≤ (r2*w3+r1*w2)) := by
  intro M a1 a2 z1 z2 z3 z4 La Lz
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (r1*w2+r2*w3) (by ring)
  · exact leM (w2+w3) (w2*D22+r1*w2^2+r1*w2*w3+r2*w3^2) (by dsimp only [D22,z1];ring)
  · exact le1 (W333+r1*w2) (by dsimp only [W333,z2];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W333+r0*w0*sp+r1*w0*sp+r0*w0^2+w0*w1*w3) (by dsimp only [M,W333,sp,z3];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2) (w1*W103+w2*W303+r2*w2*sp+r2*w1*w3) (by dsimp only [M,W103,W303,sp,z3];ring)
  · exact leM (w2+w3) (w2*C2+r0*w0*w3+r0*w3^2+r1*w2^2+r2*w3^2+w1*w2*w3) (by dsimp only [C2,M,z4];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (D22+r0*sp+r0*w0+r2*w3) (by dsimp only [D22,M,a1,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (D02+r1*sp+r2*w3) (by dsimp only [D02,M,a1,sp];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (w2*W222+w2*D22+r0*w2*sp+r0*w3*sp+r0*w0*w2+r0*w0*w3+r2*w3^2+r3*w2*w3) (by dsimp only [D22,M,W222,a1,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w2*W202+w2*D22+r1*w2*sp+r0*w0*w3+r0*w1*w3+r1*w2*w3+r2*w3^2+r3*w2*w3) (by dsimp only [D22,M,W202,a1,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W333+D22+r0*sp+r0*w0) (by dsimp only [D22,M,W333,a1,sp,z2];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W333+D02+r1*sp) (by dsimp only [D02,M,W333,a1,sp,z2];ring)
  · exact leM (w2+w3) (w2*W103+w3*W103+w2*D22+r0*w0*w2+r0*w0*w3+r0*w1*w2+r0*w1*w3+r2*w3^2) (by dsimp only [D22,M,W103,a1,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (w2*W102+w2*w2*L2+r0*w2*sp+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2+r3*w2^2+r3*w2*w3) (by dsimp only [L2,M,W102,a1,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w2*W202+w2*C2+r1*w2*sp+2*r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2+r3*w2*w3+w1*w2*w3) (by dsimp only [C2,M,W202,a1,sp,z4];ring)
  · exact leM (w1+w2+w3) (w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+2*r2*w1*w3+r2*w2*w3+r2*w3^2+r3*w1*w3) (by dsimp only [C13,M,a2];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w1) (w1*D22+sp*C1+r0*w0*w2+r2*w1*w3+w1*w2^2) (by dsimp only [C1,D22,M,a2,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w1+2*w2+2*w3) (w1*W101+2*w2*w2*L2+r0*w3*sp+r1*w3*sp+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2^2+r0*w2*w3+2*r1*w2^2+r1*w2*w3+2*r2*w1*w3+2*r2*w3^2+r3*w1*w3+2*r3*w2^2+w1^2*w3+w1*w3^2) (by dsimp only [L2,M,W101,a2,sp,z1];ring)
  · exact leM (w1+w2+w3) (w2*W333+w3*W333+w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w3+w1*w3^2) (by dsimp only [C13,M,W333,a2,z2];ring)
  · exact leM (w1+w2) (w2*W333+w1*C13+r0*w2*C2c+r1*w2*C2c+r0*w0*w1+2*r0*w0*w2+r0*w1*w2+r0*w2^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,a2,z3];ring)
  · exact leM (w1+w2+w3) (w1*W101+w2*w2*L1+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2*w3+r0*w3^2+r1*w2^2+2*r2*w1*w3+r2*w3^2+r3*w1*w3+r3*w2^2) (by dsimp only [L1,M,W101,a2,z4];ring)

include hr0 hr1 hr2 hw0 hw1 hw2 hw3 hW103_ hW202_ hW203_ hW223_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_sh_u3_C :
    let M : ℤ := w0+w1+w2+w3
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let Lb : ℤ := max 0 (max b1 b2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    (Lb + Lz ≤ (r2*w3+r1*w3)) := by
  intro M b1 b2 z1 z2 z3 z4 Lb Lz
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (r1*w3+r2*w3) (by ring)
  · exact leM (w2+w3) (w2*D22+r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D22,z1];ring)
  · exact le1 (W333+r1*w3) (by dsimp only [W333,z2];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W333+r0*w0*sp+r0*w0^2+w0*w1*w3) (by dsimp only [M,W333,sp,z3];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2) (w1*W103+w2*W303+r1*w1*sp+r1*w2*sp+r2*w2*sp+r2*w1*w3) (by dsimp only [M,W103,W303,sp,z3];ring)
  · exact leM (w2+w3) (w2*C2+r0*w0*w3+r0*w3^2+r1*w3^2+r2*w3^2+w1*w2*w3) (by dsimp only [C2,M,z4];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W333+r0*sp+r0*w0+w2*w3) (by dsimp only [M,W333,b1,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W203+r1*sp+r2*w3) (by dsimp only [M,W203,b1,sp];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W333+w0*D22+r0*w0*sp+r0*w0^2) (by dsimp only [D22,M,W333,b1,sp,z1];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w2*W202+w3*W203+r1*w2*sp+r1*w3*sp+r0*w2^2+r1*w2^2+r2*w3^2) (by dsimp only [M,W202,W203,b1,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+W333+r0*sp+r0*w0) (by dsimp only [M,W223,W333,b1,sp,z2];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W203+W333+r1*sp) (by dsimp only [M,W203,W333,b1,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W103+W333+r0*sp+r0*w0) (by dsimp only [M,W103,W333,b1,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W103+W303+r1*sp+r2*sp+r2*w1) (by dsimp only [M,W103,W303,b1,sp,z3];ring)
  · exact le1 (W333+C2+r0*w0+r0*w1) (by dsimp only [C2,M,W333,b1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+r2*w1*w3+r2*w2*w3+r2*w3^2) (by dsimp only [C12,M,b2];ring)
  · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w3+r0*w2^2+r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,b2,z1];ring)
  · exact leM (w1+2*w3) (2*w3*W333+w1*C13+2*r0*w0*w3+2*r0*w3^2+2*r1*w3^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,M,W333,b2,z2];ring)
  · exact le1 (W333+C1+r0*w0+r0*w2) (by dsimp only [C1,M,W333,b2,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,b2,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW102_ hW103_ hW202_ hW222_ hW233_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_sh_u4_C (hC2c_ : 0 ≤ w2-w3) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (2 * Lz + L1b ≤ (r2*w3+r1*w2) + (r2*w3+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W233 : ℤ := (w2+w3)*((r0+r1+r2)+w3)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW233 : 0 ≤ W233 := hW233_; clear hW233_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  refine two_mul_max5_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w2+w3) (w1*w1*L1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+2*r2*w1*w3+2*r2*w2*w3+2*r2*w3^2+r3*w1^2) (by dsimp only [L1,p1];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*r2*w1*w3+2*r2*w2*w3+2*r2*w3^2) (by dsimp only [C1,M,p2];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+2*r2*w3) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+2*r2*w3) (by dsimp only [M,W222,p3,sp];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w1+w2+w3) (w2*W222+2*w1*W333+w1*w1*L1+2*w1*L2*sp+w2*L2*sp+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+2*r2*w3^2+r3*w1^2+2*r3*w1*w2+r3*w2^2) (by dsimp only [L1,L2,W222,W333,p1,sp,z1];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2+w3) (w1*w1*L1+2*w2*w2*L1+2*r2*w1*sp+3*r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+2*r2*w3^2+r3*w1^2+2*r3*w2^2) (by dsimp only [L1,p1,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w1+w2+w3) (w2*W222+2*w1*W333+w1*C1+2*w1*L2*sp+sp*D22+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+2*r2*w3^2+2*r3*w1*w2+r3*w2*w3) (by dsimp only [C1,D22,L2,M,W222,W333,p2,sp,z1];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2+w3) (w1*C1+2*w2*w2*L1+2*r2*w1*sp+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+3*r1*w2^2+2*r1*w2*w3+r1*w3^2+2*r2*w3^2+2*r3*w2^2) (by dsimp only [C1,L1,M,p2,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (w2*W202+w3*W202+2*w2*D22+r1*w2*sp+r1*w3*sp+2*r2*w3^2) (by dsimp only [D22,M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact leM (2*w2+3*w3) (6*w2*W222+w3*W222+2*w3*W333+2*r0*w2*sp+3*r0*w3*sp+2*r0*w0*w2+3*r0*w0*w3+4*r2*w3^2+4*r3*w2*w3) (by dsimp only [M,W222,W333,p3,sp,z1];ring)
  · exact leM (w1+w2+w3) (2*w1*W333+2*w2*W333+2*w3*W333+w1*w1*L1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1^2+r3*w1^2) (by dsimp only [L1,W333,p1,z2];ring)
  · exact leM (w1+w2+w3) (2*w1*W333+2*w2*W333+2*w3*W333+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W333,p2,z2];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+2*W333+r1*sp) (by dsimp only [M,W202,W333,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+2*W333+r0*sp+r0*w0) (by dsimp only [M,W222,W333,p3,sp,z2];ring)
  · exact leM (w1+w2) (w1*W233+2*w2*W333+w1*C13+r0*w1*C2c+2*r0*w2*C2c+r1*w2*C2c+r0*w0*w1+2*r0*w0*w2+r0*w1^2+r0*w1*w2+r2*w1*w3) (by dsimp only [C13,C2c,M,W233,W333,p1,z3];ring)
  · exact leM (2*w1+2*w2+w3) (w1*W103+w1*W233+4*w2*W333+2*w3*W333+2*w1*C13+r0*w3*C2c+2*r1*w2*C2c+r1*w3*C2c+3*r0*w0*w1+6*r0*w0*w2+3*r0*w0*w3+4*r0*w1*w2+6*r0*w2^2+3*r2*w1*w3+2*w1*w3^2) (by dsimp only [C13,C2c,M,W103,W233,W333,p2,z3];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w2+2*w3) (2*w2*W103+4*w3*W103+w2*W222+2*w3*W333+r0*w2*sp+2*r0*w3*sp+r0*w0*w2+2*r0*w0*w3+2*r2*w3^2) (by dsimp only [M,W103,W222,W333,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w0) (2*w0*W103+w0*W303+r1*w0*sp+2*r2*w0*sp+2*r2*w0*w1+w0*w2^2) (by dsimp only [M,W103,W303,p3,sp,z3];ring)
  · exact leM (w1+w2+w3) (w1*C2+2*w2*C2+w1*C12+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+2*r0*w3^2+r1*w2^2+r1*w3^2+2*r2*w1*w3+2*r2*w3^2) (by dsimp only [C12,C2,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C2+w2*C2+w1*C12+w2*w2*L1+r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+2*r0*w2*w3+3*r0*w3^2+r1*w2^2+r1*w3^2+2*r2*w1*w3+2*r2*w3^2+r3*w2^2) (by dsimp only [C12,C2,L1,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (2*w2*W102+w3*W333+w2*D22+r0*w2*sp+r0*w0*w2+3*r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2+r3*w2*w3+w2*w3^2) (by dsimp only [D22,M,W102,W333,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (3*w2+4*w3) (6*w2*W102+3*w2*W202+4*w3*W333+3*r1*w2*sp+12*r0*w0*w3+4*r0*w1*w3+4*r0*w3^2+r1*w2*w3+4*r2*w3^2+6*r3*w2*w3+2*w1*w2*w3+2*w2*w3^2) (by dsimp only [M,W102,W202,W333,p3,sp,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hL3_ hW101_ hW102_ hW103_ hW111_ hW113_ hW202_ hW203_ hW212_ hW222_ hW223_ hW303_ hW333_ hC2_ hC12_ hC13_ hD12_ hD22_ in
private theorem w4_sh_sum_C (hC2c_ : 0 ≤ w2-w3) :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b + L3b + 1 ≤ (r1*w1) + (r2*w3+r1*w2) + (r2*w3+r1*w3)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let L3 : ℤ := w3-r3; have hL3 : 0 ≤ L3 := hL3_; clear hL3_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W212 : ℤ := (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW212 : 0 ≤ W212 := hW212_; clear hW212_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D12 : ℤ := r1*w1+w2*(w2+w3-r1-r2); have hD12 : 0 ≤ D12 := hD12_; clear hD12_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  refine max3_add_max3_add_max3_add_one_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ltM (w2+2*w3) (w2*W222+2*w3*W333+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [W222,W333,p1,q1,s1];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (w2+2*w3) (w2*W222+2*w3*W333+r0*w2*sp+2*r0*w3*sp+r0*w0*w2+2*r0*w0*w3+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W222,W333,p1,q1,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (w0) (w0*W303+r1*w0*sp+2*r2*w0*sp+2*r2*w0*w1+w0*w1^2+w0*w2^2) (by dsimp only [M,W303,p1,q1,s2,sp];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (3*w1+4*w2+5*w3) (2*w1*W101+2*w2*W101+3*w2*W212+w2*W222+2*w2*C12+2*r3*w3*sp+2*w2*L1*sp+sp*W101+sp*W111+6*r0*w0*w3+4*r0*w3^2+r1*w1^2+3*r1*w2^2+3*r1*w3^2+10*r2*w1*w3+8*r2*w3^2+2*r3*w1*w2+2*r3*w1*w3+4*r3*w2*w3+2*w1^3+4*w1^2*w3+2*w3^3) (by dsimp only [C12,L1,M,W101,W111,W212,W222,p1,q1,s3,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (w1+2*w2+2*w3) (w1*C12+2*w2*C12+2*w2*D22+w1*w2*L1+r0*w3*sp+r1*w3*sp+2*r0*w0*w3+r0*w3^2+r1*w1*w2+r1*w3^2+2*r2*w1*w3+4*r2*w3^2+r3*w1*w2+w1^3+w1^2*w2+3*w1^2*w3) (by dsimp only [C12,D22,L1,M,p1,q1,s3,sp];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact ltM (w1+3*w2+6*w3) (w2*W101+2*w2*W202+w2*W222+6*w3*W333+2*w1*w3*sp+r1*w1*sp+sp*W111+r0*w0*w1+6*r0*w0*w3+r0*w1^2+r0*w1*w2+7*r0*w1*w3+6*r0*w3^2+r1*w1*w3+2*r1*w2^2+2*r1*w2*w3+2*r2*w1*w3+6*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W101,W111,W202,W222,W333,p1,q2,s1,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact ltM (w2+2*w3) (w2*W202+2*w3*W333+r1*w2*sp+2*r0*w0*w3+2*r0*w1*w3+2*r0*w3^2+r1*w2*w3+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W202,W333,p1,q2,s1,sp];ring)
  · exact ltM (w2+2*w3) (w2*W222+2*w3*W333+2*r0*w0*w2+4*r0*w0*w3+2*r0*w1*w2+4*r0*w1*w3+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W222,W333,p1,q2,s2];ring)
  · exact ltM (w1+w2+w3) (w1*C2+2*w2*C2+w1*C12+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+2*r0*w3^2+r1*w2^2+r1*w3^2+2*r2*w1*w3+2*r2*w3^2+w1^3+w1^2*w2+w1^2*w3) (by dsimp only [C12,C2,M,p1,q2,s3];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (2*w1+w2) (2*w1*W333+2*w2*W333+2*w1*C13+r0*w2*sp+r1*w2*sp+r0*w0*w2+r0*w1*w2+r1*w1*w2+2*r2*w1*w3+2*w1^3) (by dsimp only [C13,M,W333,p1,q3,s1,sp];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (2*w1+w2) (w2*W303+2*w1*W333+w2*W333+2*w1*C13+r2*w2*sp+2*r2*w1*w3+2*w1^3) (by dsimp only [C13,M,W303,W333,p1,q3,s1,sp];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (2*w1+w2) (2*w3*W333+2*w1*C13+2*r0*w1*sp+2*r0*w2*sp+r1*w2*sp+2*w3*L3*sp+2*r0*w0*w1+2*r0*w0*w2+2*r2*w1*w3+2*w1^3) (by dsimp only [C13,L3,M,W333,p1,q3,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (2*w1+w2) (2*w1*W303+2*w2*W303+2*w1*C13+2*r1*w1*sp+r1*w2*sp+2*r2*w2*sp+4*r2*w1*w3+2*w1^3) (by dsimp only [C13,M,W303,p1,q3,s2,sp];ring)
  · exact ltM (2*w1+w2+2*w3) (2*w1*W101+w2*W222+2*w3*W333+2*w1*C13+2*r0*w0*w2+4*r0*w0*w3+6*r2*w1*w3+2*r2*w3^2+2*r3*w1*w3+2*w1^3+w1^2*w2+2*w1^2*w3+2*w1*w2^2+2*w1*w3^2) (by dsimp only [C13,M,W101,W222,W333,p1,q3,s3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact ltM (w1+w2+2*w3) (w2*W212+w2*W222+2*w3*W333+r1*w1*sp+sp*W101+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2*w3+2*r0*w3^2+r1*w1*w3+2*r2*w1*w3+2*r2*w3^2+2*w1*w2^2) (by dsimp only [M,W101,W212,W222,W333,p2,q1,s1,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact ltM (2*w1+4*w2+8*w3) (2*w1*W101+4*w1*W333+8*w3*W333+3*w1*D12+w2*D12+4*r0*w3*sp+w3*L2*sp+2*sp*W212+sp*W222+4*r0*w0*w2+8*r0*w0*w3+4*r0*w2^2+8*r0*w2*w3+8*r0*w3^2+r1*w1^2+3*r1*w2^2+2*r1*w2*w3+8*r2*w3^2+4*w1^2*w3) (by dsimp only [D12,L2,M,W101,W212,W222,W333,p2,q1,s1,sp];ring)
  · exact ltM (w2+2*w3) (w2*W222+2*w3*W333+2*r0*w0*w2+4*r0*w0*w3+2*r0*w2^2+4*r0*w2*w3+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W222,W333,p2,q1,s2];ring)
  · exact ltM (w1+w2+w3) (2*w1*C12+2*w2*w2*L1+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2*w3+2*r0*w3^2+r1*w1^2+r1*w2^2+r1*w3^2+2*r2*w1*w3+2*r2*w3^2+2*r3*w2^2) (by dsimp only [C12,L1,M,p2,q1,s3];ring)
  · exact ltM (w2+2*w3) (w2*W222+2*w3*W333+2*r0*w0*w2+4*r0*w0*w3+2*r0*w2*w3+4*r0*w3^2+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W222,W333,p2,q2,s1];ring)
  · exact ltM (w2+2*w3) (w2*W222+2*w3*W333+3*r0*w0*w2+6*r0*w0*w3+r0*w1*w2+2*r0*w1*w3+r0*w2^2+3*r0*w2*w3+2*r0*w3^2+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W222,W333,p2,q2,s2];ring)
  · exact ltM (w1+w2+w3) (w1*C2+w2*C2+w1*C12+w2*w2*L2+r0*w0*w1+2*r0*w0*w2+3*r0*w0*w3+2*r0*w1*w3+2*r0*w2*w3+3*r0*w3^2+r1*w3^2+2*r2*w1*w3+2*r2*w3^2+r3*w2^2+w1^3+w1^2*w2+w1^2*w3+w1*w2^2) (by dsimp only [C12,C2,L2,M,p2,q2,s3];ring)
  · exact ltM (w1+w2+w3) (2*w2*W333+2*w3*W333+2*w1*C13+r1*w2*C2c+r1*w3*C2c+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2^2+2*r0*w2*w3+r1*w1^2+2*r2*w1*w3+2*w1*w3^2) (by dsimp only [C13,C2c,M,W333,p2,q3,s1];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (2*w1+w2) (2*w1*W333+2*w2*W333+2*w1*C13+r0*w2*sp+r1*w2*sp+4*r0*w0*w1+3*r0*w0*w2+5*r0*w1*w2+2*r0*w2^2+r1*w1*w2+2*r2*w1*w3+2*w1^3) (by dsimp only [C13,M,W333,p2,q3,s2,sp];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (2*w1+w2) (w2*W303+2*w1*W333+w2*W333+2*w1*C13+r2*w2*sp+4*r0*w0*w1+2*r0*w0*w2+4*r0*w1*w2+2*r0*w2^2+2*r2*w1*w3+2*w1^3) (by dsimp only [C13,M,W303,W333,p2,q3,s2,sp];ring)
  · exact ltM (3*w1+2*w2+3*w3) (w2*W222+w2*W333+3*w3*W333+3*w1*C12+6*w1*C13+w1*D12+w2*D22+6*r0*w0*w2+9*r0*w0*w3+2*r0*w2^2+5*r0*w2*w3+3*r0*w3^2+2*r1*w1^2+r2*w1*w2+9*r2*w1*w3+3*r2*w3^2+3*r3*w1*w3+3*w1*w2^2+3*w1*w3^2) (by dsimp only [C12,C13,D12,D22,M,W222,W333,p2,q3,s3];ring)
  · exact ltM (w2+2*w3) (w2*W202+2*w3*W202+w2*W223+2*w3*W333+w2*w2*L2+2*r2*w3^2+r3*w2^2) (by dsimp only [L2,M,W202,W223,W333,p3,q1,s1];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (w2+2*w3) (w2*W202+2*w3*W202+w2*W222+2*w3*W333+r0*w2*sp+2*r0*w3*sp+r0*w0*w2+2*r0*w0*w3+2*r2*w3^2) (by dsimp only [M,W202,W222,W333,p3,q1,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (w0) (w0*W202+w0*W303+r1*w0*sp+2*r2*w0*sp+2*r2*w0*w1+w0*w2^2) (by dsimp only [M,W202,W303,p3,q1,s2,sp];ring)
  · exact ltM (w2+w3) (w2*W101+w2*W202+w3*W333+w2*w2*L2+2*r0*w0*w3+r2*w3^2+r3*w2^2+r3*w2*w3+w1^2*w3+w2*w3^2) (by dsimp only [L2,M,W101,W202,W333,p3,q1,s3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact ltM (w2+2*w3) (w2*W202+2*w3*W202+w2*W222+2*w3*W333+r0*w2*sp+r0*w3*sp+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+2*r0*w3^2+2*r2*w3^2) (by dsimp only [M,W202,W222,W333,p3,q2,s1,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact ltM (w2+2*w3) (2*w2*W202+2*w3*W202+2*w3*W333+r1*w2*sp+2*r0*w0*w3+2*r0*w1*w3+2*r0*w3^2+r1*w2*w3+2*r2*w3^2) (by dsimp only [M,W202,W333,p3,q2,s1,sp];ring)
  · exact ltM (w2+2*w3) (w2*W202+2*w3*W202+w2*W222+2*w3*W333+2*r0*w0*w2+4*r0*w0*w3+2*r0*w1*w2+4*r0*w1*w3+2*r2*w3^2) (by dsimp only [M,W202,W222,W333,p3,q2,s2];ring)
  · exact ltM (2*w1+2*w2+2*w3) (w1*W101+w1*W202+2*w2*W202+2*w3*W202+4*w1*C2+4*w2*C2+4*r0*w0*w3+2*r0*w1^2+4*r0*w1*w3+4*r0*w3^2+2*r1*w2^2+2*r1*w3^2+4*r2*w1*w3+4*r2*w3^2+w1^3) (by dsimp only [C2,M,W101,W202,p3,q2,s3];ring)
  · exact ltM (w2+2*w3) (2*w2*W103+4*w3*W103+w2*W222+2*w3*W333+2*r2*w3^2+w1^2*w2+2*w1^2*w3) (by dsimp only [M,W103,W222,W333,p3,q3,s1];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact ltM (11*w1+16*w2+29*w3) (2*w2*W103+88*w3*W103+w2*W202+6*w2*W203+12*w2*W222+6*w1*W333+26*w3*W333+2*r0*w1*sp+9*r0*w2*sp+8*r3*w1*sp+8*w1*L1*sp+22*w3*L1*sp+w3*L2*sp+sp*W203+3*sp*W212+32*r0*w0*w1+38*r0*w0*w2+8*r0*w1^2+8*r0*w1*w2+8*r0*w2^2+4*r1*w1^2+4*r1*w2^2+4*r1*w3^2+8*r2*w1^2+8*r2*w1*w3+32*r2*w3^2+3*w1^3+29*w1^2*w3) (by dsimp only [L1,L2,M,W103,W202,W203,W212,W222,W333,p3,q3,s2,sp];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact ltM (w0) (2*w0*W103+w0*W303+r1*w0*sp+2*r2*w0*sp+2*r2*w0*w1+w0*w1^2+w0*w2^2) (by dsimp only [M,W103,W303,p3,q3,s2,sp];ring)
  · exact ltM (2*w1+2*w2+2*w3) (3*w1*W101+4*w2*W102+2*w3*W103+2*w3*W113+w1*W202+2*r0*w0*w1+2*r0*w0*w2+4*r0*w0*w3+2*r0*w2^2+2*r1*w2^2+2*r1*w3^2+4*r2*w1*w3+4*r2*w3^2+w1^3+2*w1^2*w2+2*w1^2*w3) (by dsimp only [M,W101,W102,W103,W113,W202,p3,q3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW203_ hW303_ hW313_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_b1_u1_C (hC2c_ : 0 ≤ w2-w3) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b + Lb ≤ (w1*w2) + (r2*w3+r1*w3)) ∧ (L3b + La ≤ (w1*w3) + (r2*w3+r1*w2)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W313 : ℤ := w3*(r0+w3)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW313 : 0 ≤ W313 := hW313_; clear hW313_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w2+w3) (w2*w2*L1+r1*w3^2+r2*w3^2+r3*w2^2+w1*w2*w3) (by dsimp only [L1,q1];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W333+C2+r0*sp) (by dsimp only [C2,M,W333,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W203+r1*sp+r2*sp+r2*w1+w1*w2+w2^2) (by dsimp only [M,W203,b1,q1,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w1*w2+r0*w2^2+r0*w2*w3+r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,b2,q1];ring)
    · exact leM (w2+w3) (w2*C2+r0*w0*w3+r0*w1*w2+r0*w1*w3+r0*w3^2+r1*w3^2+r2*w3^2+w1*w2*w3) (by dsimp only [C2,M,q2];ring)
    · exact le1 (W333+C2+r0*w0+2*r0*w1) (by dsimp only [C2,M,W333,b1,q2];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1^2+r0*w1*w2+2*r0*w1*w3+r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,b2,q2];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W333+w0*C1+r0*w0*sp+w0*w1*w3) (by dsimp only [C1,M,W333,q3,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (2*w1+w2) (w2*W303+2*w1*C13+2*r1*w1*sp+r1*w2*sp+r2*w2*sp+2*r2*w1*w3+w1^2*w2+w1*w2^2) (by dsimp only [C13,M,W303,q3,sp];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W333+C13+r0*sp+r0*w0) (by dsimp only [C13,M,W333,b1,q3,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+C13+r1*sp+r2*sp+r2*w1) (by dsimp only [C13,M,W303,b1,q3,sp];ring)
    · exact le1 (W333+2*C1+r0*w2) (by dsimp only [C1,M,W333,b2,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W333+r1*w0*sp+w0*w1*w3) (by dsimp only [W333,s1,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2) (w1*W113+w2*W313+r2*w2*sp+r2*w1*w3) (by dsimp only [W113,W313,s1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w2+w3) (w2*W103+w3*W103+w2*D22+r0*w2*sp+r0*w1*w3+r0*w3^2+r2*w3^2) (by dsimp only [D22,M,W103,a1,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w3*W113+w2*W202+r1*w2*sp+r0*w0*w3+r0*w1*w3+r2*w3^2+w1*w2*w3) (by dsimp only [M,W113,W202,a1,s1,sp];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r1*w2*C2c+r0*w0*w2+r0*w1*w3+r0*w2^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,a2,s1];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W333+r0*w0*sp+r1*w0*sp+r0*w0^2+r0*w0*w1+w0*w1*w3) (by dsimp only [M,W333,s2,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2) (w1*W103+w2*W303+r2*w2*sp+r0*w1^2+r0*w1*w2+r2*w1*w3) (by dsimp only [M,W103,W303,s2,sp];ring)
    · exact leM (w2+w3) (w2*W103+w3*W103+w2*D22+r0*w0*w2+r0*w0*w3+2*r0*w1*w2+2*r0*w1*w3+r2*w3^2) (by dsimp only [D22,M,W103,a1,s2];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r0*w2*C2c+r1*w2*C2c+r0*w0*w1+2*r0*w0*w2+r0*w1^2+2*r0*w1*w2+r0*w2^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,a2,s2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*C12+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w1*w2+r1*w2^2+2*r2*w1*w3+r2*w3^2+r3*w1*w3) (by dsimp only [C12,M,W101,s3];ring)
    · exact leM (w1+w2+w3) (w1*W102+w2*W102+w2*C2+w1*C12+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+2*r2*w1*w3+r2*w3^2+r3*w1*w3+r3*w2*w3) (by dsimp only [C12,C2,M,W102,a1,s3];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*C12+w1*C13+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2^2+r0*w2*w3+r0*w3^2+r1*w2^2+3*r2*w1*w3+r2*w3^2+2*r3*w1*w3) (by dsimp only [C12,C13,M,W101,a2,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW222_ hW303_ hW323_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_b1_u2_C (hC1c_ : 0 ≤ w2-r2) (hC2c_ : 0 ≤ w2-w3) :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b ≤ 2*(w1*w2) + (r2*w3+r1*w3)) ∧ (L1b + L3b ≤ 2*(w1*w3) + (r2*w3+r1*w2)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W323 : ℤ := w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW323 : 0 ≤ W323 := hW323_; clear hW323_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C1c : ℤ := w2-r2; have hC1c : 0 ≤ C1c := hC1c_; clear hC1c_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w1+w2+w3) (w1*w1*L1+2*w1*w2*L1+w2*w2*L1+r1*w3^2+r2*w1^2+r2*w1*w2+r2*w1*w3+r2*w3^2+r3*w1^2+2*r3*w1*w2+r3*w2^2) (by dsimp only [L1,p1,q1];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+2*r0*w1^2+2*r0*w1*w2+2*r0*w1*w3+r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,p1,q2];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w1+w2) (w1*W101+w2*W333+r0*w2*sp+r3*w1*sp+w1*L1*sp+r0*w0*w2+r2*w1^2+2*r2*w1*w2+w1*w3^2) (by dsimp only [L1,M,W101,W333,p1,q3,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (2*w1+w2) (w2*W303+2*w1*C13+2*r1*w1*sp+r1*w2*sp+r2*w2*sp+r2*w1*w2+2*r2*w1*w3+2*w1^3+4*w1^2*w2+2*w1*w2^2) (by dsimp only [C13,M,W303,p1,q3,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+2*r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,p2,q1];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1^2+2*r0*w1*w2+2*r0*w1*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,p2,q2];ring)
    · exact le1 (W333+2*C1+2*r0*w2) (by dsimp only [C1,M,W333,p2,q3];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W333+w0*C2+w0*w2*L1+r0*w0*sp+r3*w0*w2) (by dsimp only [C2,L1,M,W333,p3,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w2*W102+w3*W202+w2*w2*L1+r1*w3*sp+r0*w1*w2+r2*w3^2+r3*w2^2+w1*w2*w3) (by dsimp only [L1,M,W102,W202,p3,q1,sp];ring)
    · exact le1 (W333+2*C2+2*r0*w1) (by dsimp only [C2,M,W333,p3,q2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w1*W102+w2*W102+w2*W103+2*w3*W103+r0*w1^2+2*r0*w1*w2+r0*w2^2+r1*w3^2+r2*w1*w2+r2*w1*w3+r2*w3^2) (by dsimp only [M,W101,W102,W103,p3,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w1+w2) (w1*W113+w2*W333+w1*w1*L1+r1*w2*C2c+r2*w1^2+r2*w1*w3+r3*w1^2+w1*w2*w3) (by dsimp only [C2c,L1,W113,W333,p1,s1];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r0*w2*C2c+r1*w2*C2c+r0*w0*w2+2*r0*w1^2+2*r0*w1*w2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,p1,s2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w3*C1+w2*C12+w1*w1*L1+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w1^2+2*r2*w1*w3+r2*w3^2+r3*w1^2+r3*w1*w3) (by dsimp only [C1,C12,L1,M,W101,p1,s3];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r1*w2*C2c+r0*w0*w2+2*r0*w1*w3+r0*w2^2+r0*w2*w3+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,p2,s1];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r1*w2*C2c+r0*w0*w1+2*r0*w0*w2+r0*w1^2+2*r0*w1*w2+r0*w1*w3+2*r0*w2^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,p2,s2];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*C12+w1*C13+r0*w0*w2+2*r0*w0*w3+2*r0*w1*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w2^2+3*r2*w1*w3+r2*w3^2+2*r3*w1*w3) (by dsimp only [C12,C13,M,W101,p2,s3];ring)
    · by_cases hs : 0 ≤ w1 + w3 - w2
      · let sp : ℤ := w1 + w3 - w2; have hsp : 0 ≤ sp := hs
        exact leM (2*w2) (2*w3*W102+w3*W323+w2*W333+w2*C2c*C1c+2*C2c*W103+C2c*W222+2*r0*w2*sp) (by dsimp only [C1c,C2c,M,W102,W103,W222,W323,W333,p3,s1,sp];ring)
      · let sp : ℤ := -(w1 + w3 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w0) (w0*W202+w0*W333+r1*w0*sp+2*w0*w1*w3) (by dsimp only [M,W202,W333,p3,s1,sp];ring)
    · exact leM (w2+w3) (2*w2*W103+2*w3*W103+w2*D22+2*r0*w1*w2+2*r0*w1*w3+r2*w3^2) (by dsimp only [D22,M,W103,p3,s2];ring)
    · exact leM (w1+w2+w3) (w1*W101+2*w2*W102+w1*C2+w3*C13+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+r2*w1*w3+r2*w3^2+r3*w2*w3) (by dsimp only [C13,C2,M,W101,W102,p3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW102_ hW103_ hW111_ hW202_ hW203_ hW223_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ in
private theorem w4_b1_u3_C :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (w1*w2) + (r2*w3+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W223 : ℤ := (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW223 : 0 ≤ W223 := hW223_; clear hW223_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w3) (w1*w1*L1+r1*w3^2+r2*w1^2+r2*w1*w3+r2*w3^2+r3*w1^2+w1*w2*w3) (by dsimp only [L1,p1];ring)
  · exact leM (w1+w2+w3) (w1*w1*L1+w1*w2*L1+w2*w2*L1+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1^2+r2*w1*w3+r2*w3^2+r3*w1^2+r3*w1*w2+r3*w2^2) (by dsimp only [L1,p1,z1];ring)
  · exact leM (w1+w2+2*w3) (w1*W111+w2*W333+2*w3*W333+r1*w2*w3+2*r1*w3^2+r2*w1*w2+r2*w1*w3) (by dsimp only [W111,W333,p1,z2];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W333+w0*C1+r0*w0*sp) (by dsimp only [C1,M,W333,p1,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (2*w1+w2) (w1*W303+w2*W303+w1*C13+2*r1*w1*sp+r1*w2*sp+r2*w2*sp+2*r2*w1*w3+w1^3+2*w1^2*w2+w1*w2^2) (by dsimp only [C13,M,W303,p1,sp,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w1^2+r0*w1*w2+r0*w1*w3+r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C12+r0*w0*w2+r0*w0*w3+r0*w1*w2+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+r2*w1*w3+r2*w2*w3+r2*w3^2) (by dsimp only [C12,M,p2];ring)
  · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w3+r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,p2,z1];ring)
  · exact leM (w1+2*w3) (2*w3*W333+w1*C13+2*r0*w0*w3+r0*w1*w2+2*r0*w2*w3+2*r0*w3^2+2*r1*w3^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,M,W333,p2,z2];ring)
  · exact le1 (W333+C1+r0*w0+2*r0*w2) (by dsimp only [C1,M,W333,p2,z3];ring)
  · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w2+r0*w1*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W333+C2+r0*sp+w2*w3) (by dsimp only [C2,M,W333,p3,sp];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+r2*w3+w1*w2) (by dsimp only [M,W202,p3,sp];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W333+w0*C2+w0*D22+r0*w0*sp) (by dsimp only [C2,D22,M,W333,p3,sp,z1];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w2*W102+w3*W202+w2*D22+r1*w3*sp+r0*w1*w2+r1*w2*w3+r2*w3^2) (by dsimp only [D22,M,W102,W202,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W223+W333+C2+r0*sp) (by dsimp only [C2,M,W223,W333,p3,sp,z2];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+W333+r1*sp+w1*w2) (by dsimp only [M,W202,W333,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 + w2 - w3
    · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
      exact le1 (W102+W333+r0*sp+r0*w0) (by dsimp only [M,W102,W333,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
      exact le1 (W103+W203+r1*sp+r2*sp+r2*w1+w1*w2+w2^2) (by dsimp only [M,W103,W203,p3,sp,z3];ring)
  · exact le1 (W333+2*C2+r0*w1) (by dsimp only [C2,M,W333,p3,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW111_ hW113_ hW202_ hW222_ hW333_ hC1_ hC2_ hC13_ hD22_ in
private theorem w4_b1_u4_C (hC2c_ : 0 ≤ w2-w3) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (w1*w3) + (r2*w3+r1*w2)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W111 : ℤ := (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW111 : 0 ≤ W111 := hW111_; clear hW111_
  let W113 : ℤ := (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW113 : 0 ≤ W113 := hW113_; clear hW113_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact leM (w1+w2) (w1*w1*L1+r1*w2^2+r2*w1^2+r2*w1*w3+r2*w2*w3+r3*w1^2+w1*w2*w3) (by dsimp only [L1,p1];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*w2*L2+r2*w0*sp+w0*L1*sp+r2*w0*w3+r3*w0*w1+w0*w2^2) (by dsimp only [L1,L2,p1,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w1+2*w2+2*w3) (w1*W111+2*w2*w2*L2+r1*w3*sp+2*r1*w2^2+r1*w2*w3+2*r2*w1*w3+2*r2*w3^2+r3*w1*w3+2*r3*w2^2+w1^2*w3+w1*w3^2) (by dsimp only [L2,W111,p1,sp,z1];ring)
  · exact leM (w1+w2+w3) (w1*W113+w2*W333+w3*W333+w1*w1*L1+r1*w2^2+r1*w2*w3+r2*w1^2+r2*w1*w3+r3*w1^2+w1*w3^2) (by dsimp only [L1,W113,W333,p1,z2];ring)
  · exact leM (w1+w2) (w2*W333+w1*C13+r0*w2*C2c+r1*w2*C2c+r0*w0*w2+r0*w1^2+r0*w1*w2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,p1,z3];ring)
  · exact leM (w1+w2+w3) (w1*W101+w2*C2+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+r1*w2^2+2*r2*w1*w3+r2*w3^2+r3*w1*w3) (by dsimp only [C2,M,W101,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C13+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+2*r2*w1*w3+r2*w2*w3+r2*w3^2+r3*w1*w3) (by dsimp only [C13,M,p2];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w1) (w1*D22+sp*C1+r0*w0*w2+r0*w1*w3+r2*w1*w3+w1*w2^2) (by dsimp only [C1,D22,M,p2,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w1+2*w2+2*w3) (w1*W101+2*w2*w2*L2+r1*w3*sp+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2^2+4*r0*w2*w3+2*r0*w3^2+2*r1*w2^2+r1*w2*w3+2*r2*w1*w3+2*r2*w3^2+r3*w1*w3+2*r3*w2^2+w1^2*w3+w1*w3^2) (by dsimp only [L2,M,W101,p2,sp,z1];ring)
  · exact leM (w1+w2+w3) (w2*W333+w3*W333+w1*C13+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r2*w1*w3+w1*w3^2) (by dsimp only [C13,M,W333,p2,z2];ring)
  · exact leM (w1+w2) (w2*W333+w1*C13+r1*w2*C2c+r0*w0*w1+2*r0*w0*w2+r0*w1*w2+r0*w1*w3+2*r0*w2^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,p2,z3];ring)
  · exact leM (w1+w2+w3) (w1*W101+w2*w2*L1+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+2*r0*w1*w3+2*r0*w2*w3+2*r0*w3^2+r1*w2^2+2*r2*w1*w3+r2*w3^2+r3*w1*w3+r3*w2^2) (by dsimp only [L1,M,W101,p2,z4];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W103+D22+r0*sp+r2*w3) (by dsimp only [D22,M,W103,p3,sp];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+r1*sp+r2*w3+w1*w3) (by dsimp only [M,W202,p3,sp];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (w3*W102+w2*W222+w2*w2*L2+r0*w2*sp+r0*w3*sp+r0*w0*w2+r2*w3^2+r3*w2^2) (by dsimp only [L2,M,W102,W222,p3,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w3*W102+w2*W202+w2*w2*L2+r1*w2*sp+r0*w1*w3+r1*w2*w3+r2*w3^2+r3*w2^2) (by dsimp only [L2,M,W102,W202,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W103+W333+D22+r0*sp) (by dsimp only [D22,M,W103,W333,p3,sp,z2];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W202+W333+r1*sp+w1*w3) (by dsimp only [M,W202,W333,p3,sp,z2];ring)
  · exact leM (w2+w3) (2*w2*W103+2*w3*W103+w2*D22+r0*w1*w2+r0*w1*w3+r2*w3^2) (by dsimp only [D22,M,W103,p3,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (w2*W102+w3*W102+w2*D22+r0*w2*sp+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2) (by dsimp only [D22,M,W102,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w3*W102+w2*W202+w2*C2+r1*w2*sp+r0*w0*w3+r0*w1*w3+r0*w3^2+r2*w3^2+w1*w2*w3) (by dsimp only [C2,M,W102,W202,p3,sp,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW202_ hW203_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ in
private theorem w4_b2_u1_C (hC2c_ : 0 ≤ w2-w3) (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L2b + Lb ≤ (r1*w2) + (r2*w3+r1*w3)) ∧ (L3b + La ≤ (r1*w3) + (r2*w3+r1*w2)) := by
  intro M a1 a2 b1 b2 q1 q2 q3 s1 s2 s3 La Lb L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let C2c : ℤ := w2-w3; have hC2c : 0 ≤ C2c := hC2c_; clear hC2c_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w2+w3) (w2*D22+r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D22,q1];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W333+w0*D22+r0*w0*sp+r0*w0^2) (by dsimp only [D22,M,W333,b1,q1,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w2*W202+w3*W203+r1*w2*sp+r1*w3*sp+r0*w2^2+r1*w2^2+r2*w3^2) (by dsimp only [M,W202,W203,b1,q1,sp];ring)
    · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w3+r0*w2^2+r0*w2*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,b2,q1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w2+w3) (w2*D22+r0*w2*sp+r0*w0*w2+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D22,M,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w2*D02+r1*w2*sp+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D02,M,q2,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W333+D22+r0*sp+2*r0*w0+r0*w1) (by dsimp only [D22,M,W333,b1,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W333+D02+r1*sp+r0*w0+r0*w1) (by dsimp only [D02,M,W333,b1,q2,sp];ring)
    · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w2*w3+2*r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,b2,q2];ring)
    · exact leM (w1+w2) (w2*W333+w1*C13+r0*w2*C2c+r0*w0*w2+r1*w1*w3+r1*w2^2+r2*w1*w3+w1*w2*w3) (by dsimp only [C13,C2c,M,W333,q3];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W103+w0*W333+w0*w1*R1+r0*w0*sp+r0*w0^2+r1*w0*w2+w0*w1*w3) (by dsimp only [M,R1,W103,W333,b1,q3,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (2*w1+w2) (4*w1*W103+w2*W203+w2*W303+2*w1*w1*R1+w1*w2*R1+r2*w2*sp+2*r1*w1*w3+r1*w2*w3+2*r2*w1*w3) (by dsimp only [M,R1,W103,W203,W303,b1,q3,sp];ring)
    · exact leM (w1+w2+w3) (w1*W101+w2*W333+w3*W333+w1*C13+2*r0*w0*w2+2*r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w2+2*r2*w1*w3+r3*w1*w3+w1*w3^2) (by dsimp only [C13,M,W101,W333,b2,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W333+r1*w2) (by dsimp only [W333,s1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W333+D22+r0*sp+r0*w0) (by dsimp only [D22,M,W333,a1,s1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W333+D02+r1*sp) (by dsimp only [D02,M,W333,a1,s1,sp];ring)
    · exact leM (w1+w2+w3) (w2*W333+w3*W333+w1*C13+r0*w0*w2+r0*w0*w3+r0*w2^2+r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w3+w1*w3^2) (by dsimp only [C13,M,W333,a2,s1];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W333+r0*sp+r0*w0+r1*w2) (by dsimp only [M,W333,s2,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+r1*sp+r2*sp+r1*w2+r2*w1) (by dsimp only [M,W303,s2,sp];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W333+w0*D22+r0*w0*sp+2*r0*w0^2+r0*w0*w1) (by dsimp only [D22,M,W333,a1,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2+w3) (w1*W202+w2*W202+w1*W333+r1*w3*sp+sp*W203+2*r0*w0*w1+r0*w0*w2+r0*w0*w3+2*r0*w1^2+2*r0*w1*w2+r0*w2^2+r1*w2^2+r1*w2*w3+r2*w3^2) (by dsimp only [M,W202,W203,W333,a1,s2,sp];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W333+w0*w1*R1+r0*w0*sp+2*r0*w0^2+r0*w0*w2+r1*w0*w2+w0*w1*w3) (by dsimp only [M,R1,W333,a2,s2,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w1+w2+w3) (w1*W103+w3*W303+w2*W333+w1*w1*R1+w1*w2*R1+r2*w3*sp+sp*C1+r0*w0*w1+3*r0*w0*w2+r0*w1*w2+2*r0*w2^2+r1*w2^2+r1*w3^2+r2*w1*w3+w1^2*w2+w1*w2^2) (by dsimp only [C1,M,R1,W103,W303,W333,a2,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+r0*w0*w3+r0*w3^2+r1*w1*w2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,M,s3];ring)
    · exact leM (w1+w2+w3) (w2*W102+w1*C2+w2*C2+w1*C12+2*r0*w0*w3+r0*w1^2+r0*w1*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2+r3*w2*w3) (by dsimp only [C12,C2,M,W102,a1,s3];ring)
    · exact leM (w1+w2+w3) (w1*W101+w1*C12+w2*D22+2*r0*w0*w2+2*r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w1*w2+2*r2*w1*w3+r2*w3^2+r3*w1*w3+w1*w2^2) (by dsimp only [C12,D22,M,W101,a2,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW102_ hW103_ hW202_ hW203_ hW222_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ in
private theorem w4_b2_u2_C (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    (L1b + L2b ≤ 2*(r1*w2) + (r2*w3+r1*w3)) ∧ (L1b + L3b ≤ 2*(r1*w3) + (r2*w3+r1*w2)) := by
  intro M p1 p2 p3 q1 q2 q3 s1 s2 s3 L1b L2b L3b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L1 : ℤ := w1+w2+w3-r1-r2-r3; have hL1 : 0 ≤ L1 := hL1_; clear hL1_
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine ⟨?_, ?_⟩
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact leM (w2+w3) (w2*D22+w1*w2*R1+w1*w3*R1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D22,R1,p1,q1];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1+w2+w3) (w2*C2+w1*w1*L1+r2*w1*sp+r0*w0*w1+r0*w0*w3+r0*w1^2+2*r0*w1*w3+r0*w3^2+2*r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2+r3*w1^2) (by dsimp only [C2,L1,M,p1,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w2*D02+w1*w2*R1+w1*w3*R1+r1*w2*sp+r0*w0*w3+r0*w1*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D02,M,R1,p1,q2,sp];ring)
    · by_cases hs : 0 ≤ w2 - w3
      · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
        exact leM (2*w1+w2) (w2*W333+2*w1*C13+2*w1*w1*R1+r0*w2*sp+r0*w0*w2+r0*w1*w2+2*r1*w1*w2+2*r1*w1*w3+2*r1*w2^2+2*r2*w1*w3) (by dsimp only [C13,M,R1,W333,p1,q3,sp];ring)
      · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (2*w1+w2) (w2*W303+2*w1*C13+2*w1*w1*R1+r2*w2*sp+r1*w1*w2+2*r1*w1*w3+r1*w2^2+r1*w2*w3+2*r2*w1*w3) (by dsimp only [C13,M,R1,W303,p1,q3,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact leM (w1+w2+w3) (2*w2*w2*L2+sp*C12+2*r0*w0*w2+r0*w0*w3+2*r0*w2*w3+r0*w3^2+2*r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2+2*r3*w2^2+2*w1*w2^2) (by dsimp only [C12,L2,M,p2,q1,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w2*w2*L2+r0*w2*sp+r0*w3*sp+r1*w2*sp+r1*w3*sp+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w3^2+r3*w2^2+w1^2*w2+w1^2*w3) (by dsimp only [L2,M,p2,q1,sp];ring)
    · exact leM (w2+w3) (w2*D22+w1*w2*R1+w1*w3*R1+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2*w3+2*r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D22,M,R1,p2,q2];ring)
    · exact leM (w1+w2+w3) (w2*W333+w3*W333+2*w1*C13+2*r0*w0*w2+2*r0*w0*w3+2*r0*w2^2+2*r0*w2*w3+2*r1*w2^2+2*r1*w2*w3+2*r2*w1*w3+r3*w1*w3+w1*w3^2) (by dsimp only [C13,M,W333,p2,q3];ring)
    · by_cases hs : 0 ≤ w2 + w3 - w1
      · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
        exact leM (w2+w3) (w1*W202+w2*D22+r1*w2*sp+r1*w3*sp+sp*W202+r2*w3^2) (by dsimp only [D22,M,W202,p3,q1,sp];ring)
      · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
        exact leM (w0) (w0*W333+2*w0*D22+r0*w0*sp+r0*w0^2) (by dsimp only [D22,M,W333,p3,q1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w2
      · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
        exact le1 (W333+2*D22+2*r0*sp+2*r0*w0) (by dsimp only [D22,M,W333,p3,q2,sp];ring)
      · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
        exact le1 (W333+2*D02+2*r1*sp) (by dsimp only [D02,M,W333,p3,q2,sp];ring)
    · exact leM (w1+w2+w3) (w1*W102+w1*W103+w2*W103+2*w3*W103+w2*W202+w1*w1*R1+r0*w2^2+2*r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2+w1^2*w3) (by dsimp only [M,R1,W102,W103,W202,p3,q3];ring)
  ·
    refine max3_add_max3_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact le1 (W333+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W333,p1,s1];ring)
    · by_cases hs : 0 ≤ w1 + w2 - w3
      · let sp : ℤ := w1 + w2 - w3; have hsp : 0 ≤ sp := hs
        exact le1 (W333+w1*R1+r0*sp+r0*w0+r1*w2+r1*w3) (by dsimp only [M,R1,W333,p1,s2,sp];ring)
      · let sp : ℤ := -(w1 + w2 - w3); have hsp : 0 ≤ sp := by omega
        exact le1 (W303+w1*R1+r1*sp+r2*sp+r1*w2+r1*w3+r2*w1) (by dsimp only [M,R1,W303,p1,s2,sp];ring)
    · exact leM (w1+w2+w3) (w1*C12+w2*C12+w1*w1*L1+r0*w0*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+2*r1*w3^2+r2*w1^2+r2*w1*w3+r2*w3^2+r3*w1^2) (by dsimp only [C12,L1,M,p1,s3];ring)
    · exact leM (w1+w2+w3) (w1*W333+w2*W333+w3*W333+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W333,p2,s1];ring)
    · exact le1 (W333+w1*R1+2*r0*w0+2*r0*w2+r1*w2+r1*w3) (by dsimp only [M,R1,W333,p2,s2];ring)
    · exact leM (w1+w2+w3) (w2*C2+2*w1*C12+r0*w0*w2+2*r0*w0*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w2^2+2*r1*w2*w3+2*r1*w3^2+r2*w1*w2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,p2,s3];ring)
    · by_cases hs : 0 ≤ w2 + w3 - w1
      · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
        exact le1 (W202+W333+r1*sp) (by dsimp only [M,W202,W333,p3,s1,sp];ring)
      · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
        exact le1 (W222+W333+r0*sp+r0*w0) (by dsimp only [M,W222,W333,p3,s1,sp];ring)
    · by_cases hs : 0 ≤ w1 - w3
      · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
        exact leM (w0) (w0*W222+w0*W333+2*r0*w0*sp+2*r0*w0^2) (by dsimp only [M,W222,W333,p3,s2,sp];ring)
      · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
        exact leM (w2+w3) (w2*W202+w2*W203+2*w3*W203+2*r1*w2*sp+2*r1*w3*sp+r0*w2^2+r1*w2^2+r2*w3^2) (by dsimp only [M,W202,W203,p3,s2,sp];ring)
    · exact le1 (W333+2*C2+w1*R1+r1*w2+r1*w3) (by dsimp only [C2,M,R1,W333,p3,s3];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL2_ hW103_ hW202_ hW203_ hW222_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ in
private theorem w4_b2_u3_C (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (r1*w2) + (r2*w3+r1*w3)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (w1*R1+r1*w2+r1*w3+r2*w3) (by dsimp only [R1,p1];ring)
  · exact leM (w2+w3) (w2*D22+w1*w2*R1+w1*w3*R1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D22,R1,p1,z1];ring)
  · exact le1 (W333+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W333,p1,z2];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W333+w0*w1*R1+r0*w0*sp+r0*w0^2+r1*w0*w2+w0*w1*w3) (by dsimp only [M,R1,W333,p1,sp,z3];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2) (w1*W103+w2*W303+w1*w1*R1+w1*w2*R1+r2*w2*sp+r1*w1*w3+r1*w2*w3+r2*w1*w3) (by dsimp only [M,R1,W103,W303,p1,sp,z3];ring)
  · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w3+r0*w1^2+r0*w1*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w2*w3+r2*w3^2) (by dsimp only [C1,M,p2];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w1+w2+w3) (2*w2*w2*L2+sp*C12+2*r0*w0*w2+r0*w0*w3+2*r0*w2*w3+r0*w3^2+2*r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2+2*r3*w2^2+2*w1*w2^2) (by dsimp only [C12,L2,M,p2,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w2*w2*L2+r0*w2*sp+r0*w3*sp+r1*w2*sp+r1*w3*sp+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w3^2+r3*w2^2+w1^2*w2+w1^2*w3) (by dsimp only [L2,M,p2,sp,z1];ring)
  · exact leM (w1+w2+w3) (w1*W333+w2*W333+w3*W333+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W333,p2,z2];ring)
  · exact leM (w1+w2+w3) (w2*W333+w3*W333+w1*C13+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w3+w1*w3^2) (by dsimp only [C13,M,W333,p2,z3];ring)
  · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+r2*w3) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+r2*w3) (by dsimp only [M,W222,p3,sp];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (w1*W202+w2*D22+r1*w2*sp+r1*w3*sp+sp*W202+r2*w3^2) (by dsimp only [D22,M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact leM (w0) (w0*W333+2*w0*D22+r0*w0*sp+r0*w0^2) (by dsimp only [D22,M,W333,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+W333+r1*sp) (by dsimp only [M,W202,W333,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+W333+r0*sp+r0*w0) (by dsimp only [M,W222,W333,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W103+w0*W333+w0*D22+r0*w0*sp+r0*w0^2) (by dsimp only [D22,M,W103,W333,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2+w3) (w1*W103+w3*W103+w1*W202+w2*W202+w2*W203+w3*W203+r1*w1*sp+r1*w2*sp+r1*w3*sp+r0*w2^2+r1*w2^2+r2*w1*w3+r2*w3^2) (by dsimp only [M,W103,W202,W203,p3,sp,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W333+C2+D22+r0*sp+r0*w0) (by dsimp only [C2,D22,M,W333,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W333+C2+D02+r1*sp) (by dsimp only [C2,D02,M,W333,p3,sp,z4];ring)

include hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL2_ hW103_ hW202_ hW203_ hW222_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ in
private theorem w4_b2_u4_C (hR1_ : 0 ≤ w1-r1) :
    let M : ℤ := w0+w1+w2+w3
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    (L1b + Lz ≤ (r1*w3) + (r2*w3+r1*w2)) := by
  intro M z1 z2 z3 z4 p1 p2 p3 Lz L1b
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hr1_ : 0 ≤ r1 := le_of_lt hr1; have hr2_ : 0 ≤ r2 := le_of_lt hr2; have hr3_ : 0 ≤ r3 := le_of_lt hr3; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let L2 : ℤ := w2+w3-r2-r3; have hL2 : 0 ≤ L2 := hL2_; clear hL2_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let W202 : ℤ := (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW202 : 0 ≤ W202 := hW202_; clear hW202_
  let W203 : ℤ := (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3); have hW203 : 0 ≤ W203 := hW203_; clear hW203_
  let W222 : ℤ := (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3); have hW222 : 0 ≤ W222 := hW222_; clear hW222_
  let W303 : ℤ := w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)); have hW303 : 0 ≤ W303 := hW303_; clear hW303_
  let W333 : ℤ := w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)); have hW333 : 0 ≤ W333 := hW333_; clear hW333_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  let D02 : ℤ := r0*(w0+w1)+r1*w1+w2*(w2+w3-r1-r2-r0); have hD02 : 0 ≤ D02 := hD02_; clear hD02_
  let D22 : ℤ := w2*(w2+w3-r2); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let R1 : ℤ := w1-r1; have hR1 : 0 ≤ R1 := hR1_; clear hR1_
  refine max3_add_max5_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le1 (w1*R1+r1*w2+r1*w3+r2*w3) (by dsimp only [R1,p1];ring)
  · exact leM (w2+w3) (w2*D22+w1*w2*R1+w1*w3*R1+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w3^2) (by dsimp only [D22,R1,p1,z1];ring)
  · exact le1 (W333+w1*R1+r1*w2+r1*w3) (by dsimp only [R1,W333,p1,z2];ring)
  · by_cases hs : 0 ≤ w2 - w3
    · let sp : ℤ := w2 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W333+w0*w1*R1+r0*w0*sp+r0*w0^2+r1*w0*w2+w0*w1*w3) (by dsimp only [M,R1,W333,p1,sp,z3];ring)
    · let sp : ℤ := -(w2 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2) (w1*W103+w2*W303+w1*w1*R1+w1*w2*R1+r2*w2*sp+r1*w1*w3+r1*w2*w3+r2*w1*w3) (by dsimp only [M,R1,W103,W303,p1,sp,z3];ring)
  · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w3+r0*w1^2+r0*w1*w3+r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,p1,z4];ring)
  · exact leM (w1+w2+w3) (w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w2*w3+r2*w3^2) (by dsimp only [C1,M,p2];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact leM (w1+w2+w3) (2*w2*w2*L2+sp*C12+2*r0*w0*w2+r0*w0*w3+2*r0*w2*w3+r0*w3^2+2*r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2+2*r3*w2^2+2*w1*w2^2) (by dsimp only [C12,L2,M,p2,sp,z1];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact leM (w2+w3) (w2*w2*L2+r0*w2*sp+r0*w3*sp+r1*w2*sp+r1*w3*sp+r0*w0*w2+r0*w0*w3+r0*w2*w3+r0*w3^2+r1*w2*w3+r1*w3^2+r2*w3^2+r3*w2^2+w1^2*w2+w1^2*w3) (by dsimp only [L2,M,p2,sp,z1];ring)
  · exact leM (w1+w2+w3) (w1*W333+w2*W333+w3*W333+w1*C1+r0*w0*w2+r0*w0*w3+r0*w2^2+2*r0*w2*w3+r0*w3^2+r1*w2^2+2*r1*w2*w3+r1*w3^2) (by dsimp only [C1,M,W333,p2,z2];ring)
  · exact leM (w1+w2+w3) (w2*W333+w3*W333+w1*C13+r0*w0*w1+2*r0*w0*w2+2*r0*w0*w3+r0*w1*w2+2*r0*w2^2+2*r0*w2*w3+r1*w2^2+r1*w2*w3+r2*w1*w3+w1*w3^2) (by dsimp only [C13,M,W333,p2,z3];ring)
  · exact leM (w1+w2+w3) (w2*C2+w1*C12+r0*w0*w1+r0*w0*w2+2*r0*w0*w3+r0*w1*w3+r0*w2^2+2*r0*w2*w3+2*r0*w3^2+r1*w2^2+r1*w2*w3+r1*w3^2+r2*w1*w3+r2*w3^2) (by dsimp only [C12,C2,M,p2,z4];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+r1*sp+r2*w3) (by dsimp only [M,W202,p3,sp];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+r0*sp+r0*w0+r2*w3) (by dsimp only [M,W222,p3,sp];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact leM (w2+w3) (w1*W202+w2*D22+r1*w2*sp+r1*w3*sp+sp*W202+r2*w3^2) (by dsimp only [D22,M,W202,p3,sp,z1];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact leM (w0) (w0*W333+2*w0*D22+r0*w0*sp+r0*w0^2) (by dsimp only [D22,M,W333,p3,sp,z1];ring)
  · by_cases hs : 0 ≤ w2 + w3 - w1
    · let sp : ℤ := w2 + w3 - w1; have hsp : 0 ≤ sp := hs
      exact le1 (W202+W333+r1*sp) (by dsimp only [M,W202,W333,p3,sp,z2];ring)
    · let sp : ℤ := -(w2 + w3 - w1); have hsp : 0 ≤ sp := by omega
      exact le1 (W222+W333+r0*sp+r0*w0) (by dsimp only [M,W222,W333,p3,sp,z2];ring)
  · by_cases hs : 0 ≤ w1 - w3
    · let sp : ℤ := w1 - w3; have hsp : 0 ≤ sp := hs
      exact leM (w0) (w0*W103+w0*W333+w0*D22+r0*w0*sp+r0*w0^2) (by dsimp only [D22,M,W103,W333,p3,sp,z3];ring)
    · let sp : ℤ := -(w1 - w3); have hsp : 0 ≤ sp := by omega
      exact leM (w1+w2+w3) (w1*W103+w3*W103+w1*W202+w2*W202+w2*W203+w3*W203+r1*w1*sp+r1*w2*sp+r1*w3*sp+r0*w2^2+r1*w2^2+r2*w1*w3+r2*w3^2) (by dsimp only [M,W103,W202,W203,p3,sp,z3];ring)
  · by_cases hs : 0 ≤ w1 - w2
    · let sp : ℤ := w1 - w2; have hsp : 0 ≤ sp := hs
      exact le1 (W333+C2+D22+r0*sp+r0*w0) (by dsimp only [C2,D22,M,W333,p3,sp,z4];ring)
    · let sp : ℤ := -(w1 - w2); have hsp : 0 ≤ sp := by omega
      exact le1 (W333+C2+D02+r1*sp) (by dsimp only [C2,D02,M,W333,p3,sp,z4];ring)

end Wide4Octa

private theorem wide4_abz_exists
    (r0 r1 r2 r3 w0 w1 w2 w3 : ℤ)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hL0_ : 0 ≤ w0+w1+w2+w3-r0-r1-r2-r3)
    (hL1_ : 0 ≤ w1+w2+w3-r1-r2-r3)
    (hL2_ : 0 ≤ w2+w3-r2-r3)
    (hL3_ : 0 ≤ w3-r3)
    (hW002_ : 0 ≤ (w0+w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w0+w1+w2+w3)*r0+r1*(w1+w2+w3)+r2*(w2+w3)+r3*w3))
    (hW101_ : 0 ≤ (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW102_ : 0 ≤ (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW103_ : 0 ≤ (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW111_ : 0 ≤ (w1+w2+w3)*(r0+(w1+w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW112_ : 0 ≤ (w1+w2+w3)*(r0+(w2+w3))+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW113_ : 0 ≤ (w1+w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW122_ : 0 ≤ (w1+w2+w3)*((r0+r1)+(w2+w3))-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW123_ : 0 ≤ (w1+w2+w3)*((r0+r1)+w3)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
    (hW202_ : 0 ≤ (w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3))
    (hW203_ : 0 ≤ (w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3))
    (hW212_ : 0 ≤ (w2+w3)*(r0+(w2+w3))+r1*(w1)-((w2+w3)*(r0+r1+r2)+r3*w3))
    (hW213_ : 0 ≤ (w2+w3)*(r0+w3)+r1*(w1+w2)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3))
    (hW222_ : 0 ≤ (w2+w3)*((r0+r1)+(w2+w3))-((w2+w3)*(r0+r1+r2)+r3*w3))
    (hW223_ : 0 ≤ (w2+w3)*((r0+r1)+w3)+r2*(w2)-((w2+w3)*(r0+r1+r2)+r3*w3))
    (hW233_ : 0 ≤ (w2+w3)*((r0+r1+r2)+w3)-((w2+w3)*(r0+r1+r2)+r3*w3))
    (hW303_ : 0 ≤ w3*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)))
    (hW313_ : 0 ≤ w3*(r0+w3)+r1*(w1+w2)+r2*(w2)-(w3*(r0+r1+r2+r3)))
    (hW323_ : 0 ≤ w3*((r0+r1)+w3)+r2*(w2)-(w3*(r0+r1+r2+r3)))
    (hW333_ : 0 ≤ w3*((r0+r1+r2)+w3)-(w3*(r0+r1+r2+r3)))
    :
    let M : ℤ := w0+w1+w2+w3
    let a1 : ℤ := r0*(2*w2+w3-M)+(r1+r2)*w2-w2*(w2+w3)
    let a2 : ℤ := r0*(2*w1+w3-M)+r1*w1-w1*(w1+w3)
    let b1 : ℤ := r0*(w2+2*w3-M)+(r1+r2+r3)*w3-w3*(w2+w3)
    let b2 : ℤ := r0*(2*w1+w2-M)+r1*w1-w1*(w1+w2)
    let z1 : ℤ := r2*w2-w2*w2
    let z2 : ℤ := r2*w3-w3*(w3-r3)
    let z3 : ℤ := r0*(w1+2*w3-M)+(r1+r2+r3)*w3-w3*(w1+w3)
    let z4 : ℤ := r0*(w1+2*w2-M)+(r1+r2)*w2-w2*(w1+w2)
    let p1 : ℤ := r1*w1-w1*w1
    let p2 : ℤ := r0*(2*w1-M)+r1*w1-w1*w1
    let p3 : ℤ := r0*(2*(w2+w3)-M)+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)
    let q1 : ℤ := (r1+r2)*w2-w2*w2
    let q2 : ℤ := r0*(2*w2-M)+(r1+r2)*w2-w2*w2
    let q3 : ℤ := r0*(2*(w1+w3)-M)+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)
    let s1 : ℤ := (r1+r2+r3)*w3-w3*w3
    let s2 : ℤ := r0*(2*w3-M)+(r1+r2+r3)*w3-w3*w3
    let s3 : ℤ := r0*(2*(w1+w2)-M)+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)
    let La : ℤ := max 0 (max a1 a2)
    let Lb : ℤ := max 0 (max b1 b2)
    let Lz : ℤ := max 0 (max z1 (max z2 (max z3 z4)))
    let L1b : ℤ := max p1 (max p2 p3)
    let L2b : ℤ := max q1 (max q2 q3)
    let L3b : ℤ := max s1 (max s2 s3)
    let Ua : ℤ := min (w1*w2) (r1*w2)
    let Ub : ℤ := min (w1*w3) (r1*w3)
    let Uz : ℤ := w2*w3
    let U1 : ℤ := r1*w1
    let U2 : ℤ := min (w2*w3) (min (r2*w2) (r2*w3)) + r1*w2
    let U3 : ℤ := min (w2*w3) (min (r2*w2) (r2*w3)) + r1*w3
    ∃ a b z : ℤ,
      La ≤ a ∧ a ≤ Ua ∧ Lb ≤ b ∧ b ≤ Ub ∧ Lz ≤ z ∧ z ≤ Uz ∧
      L1b ≤ a + b ∧ a + b ≤ U1 ∧ L2b ≤ a + z ∧ a + z ≤ U2 ∧ L3b ≤ b + z ∧ b + z ≤ U3 := by
  intro M a1 a2 b1 b2 z1 z2 z3 z4 p1 p2 p3 q1 q2 q3 s1 s2 s3 La Lb Lz L1b L2b L3b Ua Ub Uz U1 U2 U3
  obtain ⟨hC1_, hC2_, hC12_, hC13_, hD02_, hD12_, hD22_⟩ :=
    wide4_extra_cuts r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3
      hL2_ hW101_ hW102_ hW103_ hW202_ hW212_
  obtain ⟨h3, h4, h8⟩ := w4_sh_noUx1 r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW101_ hW103_ hW202_ hW203_ hW223_ hC1_ hC2_ hD02_ hD22_
  obtain ⟨h16, h18, h23⟩ := w4_sh_noUx2 r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW101_ hW103_ hW112_ hW113_ hW202_ hW203_ hW212_ hW213_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_
  have hUx2_cases :
      (min (w2*w3) (min (r2*w2) (r2*w3)) = w2*w3) ∨
      (0 ≤ w3 - w2 ∧ min (w2*w3) (min (r2*w2) (r2*w3)) = r2*w2) ∨
      (0 ≤ w2 - r2 ∧ 0 ≤ w2 - w3 ∧ min (w2*w3) (min (r2*w2) (r2*w3)) = r2*w3) := by
    by_cases h1 : w2 ≤ r2 ∧ w3 ≤ r2
    · left
      have ha : w2*w3 ≤ r2*w2 := by rw [mul_comm w2 w3]; exact mul_le_mul_of_nonneg_right h1.2 (le_of_lt hw2)
      have hb : w2*w3 ≤ r2*w3 := mul_le_mul_of_nonneg_right h1.1 (le_of_lt hw3)
      omega
    · by_cases h2 : w2 ≤ w3
      · right; left; refine ⟨by omega, ?_⟩
        have ha : r2*w2 ≤ w2*w3 := by rw [mul_comm r2 w2]; exact mul_le_mul_of_nonneg_left (by omega) (le_of_lt hw2)
        have hb : r2*w2 ≤ r2*w3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hr2)
        omega
      · right; right; refine ⟨by omega, by omega, ?_⟩
        have ha : r2*w3 ≤ w2*w3 := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hw3)
        have hb : r2*w3 ≤ r2*w2 := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hr2)
        omega
  by_cases hrw : w1 ≤ r1
  · have hUa_eq : Ua = w1*w2 := min_eq_left (mul_le_mul_of_nonneg_right hrw (le_of_lt hw2))
    have hUb_eq : Ub = w1*w3 := min_eq_left (mul_le_mul_of_nonneg_right hrw (le_of_lt hw3))
    rw [hUa_eq, hUb_eq]
    obtain ⟨h1, h2, h7, h9, h11⟩ := w4_b1_noUx r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr2 hr3 hw1 hw2 hw3 hL1_ hW102_ hW103_ hW113_ hC1_ hC2_ hC12_ hC13_
    rcases hUx2_cases with hUx | ⟨hB2_, hUx⟩ | ⟨hC1c_, hC2c_, hUx⟩
    · rw [show U2 = w2*w3+r1*w2 by dsimp only [U2]; rw [hUx], show U3 = w2*w3+r1*w3 by dsimp only [U3]; rw [hUx]]
      obtain ⟨h5, h6, h20, h22⟩ := w4_sh_u1_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW113_ hW202_ hW203_ hW213_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_ hD22_
      have h10 := w4_sh_u2_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL2_ hW101_ hW103_ hW113_ hW202_ hW222_ hW223_ hC1_ hC2_ hC13_ hD02_ hD22_
      have h12 := w4_sh_u3_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW103_ hW112_ hW202_ hW203_ hW222_ hW223_ hC1_ hC2_ hC12_ hD22_
      have h24 := w4_sh_u4_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW102_ hW103_ hW112_ hW113_ hW123_ hW202_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_
      have h25 := w4_sh_sum_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW122_ hW123_ hW202_ hW203_ hW212_ hW213_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_
      obtain ⟨h15, h17⟩ := w4_b1_u1_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_
      obtain ⟨h19, h21⟩ := w4_b1_u2_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW111_ hW112_ hW113_ hW202_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_
      have h13 := w4_b1_u3_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW111_ hW112_ hW123_ hW202_ hW203_ hW222_ hW223_ hC1_ hC2_ hC12_
      have h14 := w4_b1_u4_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW111_ hW113_ hW123_ hW202_ hW222_ hW223_ hC1_ hC2_ hC13_ hD22_
      exact exists_int_octahedral La (w1*w2) Lb (w1*w3) Lz Uz L1b U1 L2b (w2*w3+r1*w2) L3b (w2*w3+r1*w3)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    · rw [show U2 = r2*w2+r1*w2 by dsimp only [U2]; rw [hUx], show U3 = r2*w2+r1*w3 by dsimp only [U3]; rw [hUx]]
      obtain ⟨h5, h6, h20, h22⟩ := w4_sh_u1_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW202_ hW203_ hW212_ hW213_ hW303_ hW313_ hW323_ hC1_ hC2_ hC12_ hC13_ hB2_
      have h10 := w4_sh_u2_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW002_ hW101_ hW102_ hW103_ hW223_ hW303_ hW323_ hC1_ hC2_ hC13_ hD22_
      have h12 := w4_sh_u3_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hw0 hw1 hw2 hw3 hW103_ hW203_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_
      have h24 := w4_sh_u4_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL3_ hW102_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ hB2_
      have h25 := w4_sh_sum_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW202_ hW212_ hW213_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_
      obtain ⟨h15, h17⟩ := w4_b1_u1_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW203_ hW303_ hW313_ hW323_ hC1_ hC2_ hC12_ hC13_
      obtain ⟨h19, h21⟩ := w4_b1_u2_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW303_ hW313_ hW323_ hC1_ hC2_ hC12_ hC13_ hD12_
      have h13 := w4_b1_u3_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW111_ hW202_ hW203_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_
      have h14 := w4_b1_u4_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW111_ hW113_ hW223_ hW303_ hW323_ hC1_ hC2_ hC13_ hD22_
      exact exists_int_octahedral La (w1*w2) Lb (w1*w3) Lz Uz L1b U1 L2b (r2*w2+r1*w2) L3b (r2*w2+r1*w3)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    · rw [show U2 = r2*w3+r1*w2 by dsimp only [U2]; rw [hUx], show U3 = r2*w3+r1*w3 by dsimp only [U3]; rw [hUx]]
      obtain ⟨h5, h6, h20, h22⟩ := w4_sh_u1_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW202_ hW203_ hW213_ hW303_ hW313_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_ hD22_ hC2c_
      have h10 := w4_sh_u2_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW202_ hW222_ hW303_ hW333_ hC1_ hC2_ hC13_ hD02_ hD22_ hC2c_
      have h12 := w4_sh_u3_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hw0 hw1 hw2 hw3 hW103_ hW202_ hW203_ hW223_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_
      have h24 := w4_sh_u4_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW102_ hW103_ hW202_ hW222_ hW233_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ hC2c_
      have h25 := w4_sh_sum_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hL3_ hW101_ hW102_ hW103_ hW111_ hW113_ hW202_ hW203_ hW212_ hW222_ hW223_ hW303_ hW333_ hC2_ hC12_ hC13_ hD12_ hD22_ hC2c_
      obtain ⟨h15, h17⟩ := w4_b1_u1_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW203_ hW303_ hW313_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ hC2c_
      obtain ⟨h19, h21⟩ := w4_b1_u2_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW102_ hW103_ hW113_ hW202_ hW222_ hW303_ hW323_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ hC1c_ hC2c_
      have h13 := w4_b1_u3_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW102_ hW103_ hW111_ hW202_ hW203_ hW223_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_
      have h14 := w4_b1_u4_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW111_ hW113_ hW202_ hW222_ hW333_ hC1_ hC2_ hC13_ hD22_ hC2c_
      exact exists_int_octahedral La (w1*w2) Lb (w1*w3) Lz Uz L1b U1 L2b (r2*w3+r1*w2) L3b (r2*w3+r1*w3)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  · have hR1_ : 0 ≤ w1 - r1 := by omega
    have hUa_eq : Ua = r1*w2 := min_eq_right (mul_le_mul_of_nonneg_right (by omega) (le_of_lt hw2))
    have hUb_eq : Ub = r1*w3 := min_eq_right (mul_le_mul_of_nonneg_right (by omega) (le_of_lt hw3))
    rw [hUa_eq, hUb_eq]
    obtain ⟨h1, h2, h7, h9, h11⟩ := w4_b2_noUx r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW123_ hW202_ hW203_ hW222_ hW223_ hC1_ hC12_ hC13_ hD02_ hD22_ hR1_
    rcases hUx2_cases with hUx | ⟨hB2_, hUx⟩ | ⟨hC1c_, hC2c_, hUx⟩
    · rw [show U2 = w2*w3+r1*w2 by dsimp only [U2]; rw [hUx], show U3 = w2*w3+r1*w3 by dsimp only [U3]; rw [hUx]]
      obtain ⟨h5, h6, h20, h22⟩ := w4_sh_u1_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW113_ hW202_ hW203_ hW213_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_ hD22_
      have h10 := w4_sh_u2_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL2_ hW101_ hW103_ hW113_ hW202_ hW222_ hW223_ hC1_ hC2_ hC13_ hD02_ hD22_
      have h12 := w4_sh_u3_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW103_ hW112_ hW202_ hW203_ hW222_ hW223_ hC1_ hC2_ hC12_ hD22_
      have h24 := w4_sh_u4_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW102_ hW103_ hW112_ hW113_ hW123_ hW202_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_
      have h25 := w4_sh_sum_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW122_ hW123_ hW202_ hW203_ hW212_ hW213_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_
      obtain ⟨h15, h17⟩ := w4_b2_u1_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW202_ hW203_ hW222_ hW223_ hC2_ hC12_ hC13_ hD02_ hD22_ hR1_
      obtain ⟨h19, h21⟩ := w4_b2_u2_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hW101_ hW103_ hW123_ hW202_ hW203_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ hR1_
      have h13 := w4_b2_u3_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr3 hw0 hw1 hw2 hw3 hW102_ hW103_ hW202_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_ hR1_
      have h14 := w4_b2_u4_A r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr3 hw0 hw1 hw2 hw3 hW102_ hW103_ hW202_ hW222_ hW223_ hC1_ hC2_ hC12_ hC13_ hD22_ hR1_
      exact exists_int_octahedral La (r1*w2) Lb (r1*w3) Lz Uz L1b U1 L2b (w2*w3+r1*w2) L3b (w2*w3+r1*w3)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    · rw [show U2 = r2*w2+r1*w2 by dsimp only [U2]; rw [hUx], show U3 = r2*w2+r1*w3 by dsimp only [U3]; rw [hUx]]
      obtain ⟨h5, h6, h20, h22⟩ := w4_sh_u1_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW202_ hW203_ hW212_ hW213_ hW303_ hW313_ hW323_ hC1_ hC2_ hC12_ hC13_ hB2_
      have h10 := w4_sh_u2_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW002_ hW101_ hW102_ hW103_ hW223_ hW303_ hW323_ hC1_ hC2_ hC13_ hD22_
      have h12 := w4_sh_u3_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hw0 hw1 hw2 hw3 hW103_ hW203_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_
      have h24 := w4_sh_u4_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL3_ hW102_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ hB2_
      have h25 := w4_sh_sum_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW101_ hW102_ hW103_ hW202_ hW212_ hW213_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_
      obtain ⟨h15, h17⟩ := w4_b2_u1_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hW101_ hW102_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC12_ hC13_ hR1_
      obtain ⟨h19, h21⟩ := w4_b2_u2_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW103_ hW202_ hW222_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ hD02_ hR1_
      have h13 := w4_b2_u3_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ hR1_
      have h14 := w4_b2_u4_B r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL0_ hL1_ hW103_ hW202_ hW222_ hW223_ hW303_ hW323_ hC1_ hC2_ hC12_ hC13_ hR1_
      exact exists_int_octahedral La (r1*w2) Lb (r1*w3) Lz Uz L1b U1 L2b (r2*w2+r1*w2) L3b (r2*w2+r1*w3)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
    · rw [show U2 = r2*w3+r1*w2 by dsimp only [U2]; rw [hUx], show U3 = r2*w3+r1*w3 by dsimp only [U3]; rw [hUx]]
      obtain ⟨h5, h6, h20, h22⟩ := w4_sh_u1_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW202_ hW203_ hW213_ hW303_ hW313_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD12_ hD22_ hC2c_
      have h10 := w4_sh_u2_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW101_ hW102_ hW103_ hW202_ hW222_ hW303_ hW333_ hC1_ hC2_ hC13_ hD02_ hD22_ hC2c_
      have h12 := w4_sh_u3_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hw0 hw1 hw2 hw3 hW103_ hW202_ hW203_ hW223_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_
      have h24 := w4_sh_u4_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW102_ hW103_ hW202_ hW222_ hW233_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD22_ hC2c_
      have h25 := w4_sh_sum_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hL3_ hW101_ hW102_ hW103_ hW111_ hW113_ hW202_ hW203_ hW212_ hW222_ hW223_ hW303_ hW333_ hC2_ hC12_ hC13_ hD12_ hD22_ hC2c_
      obtain ⟨h15, h17⟩ := w4_b2_u1_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hW101_ hW102_ hW103_ hW202_ hW203_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ hC2c_ hR1_
      obtain ⟨h19, h21⟩ := w4_b2_u2_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL1_ hL2_ hW102_ hW103_ hW202_ hW203_ hW222_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ hR1_
      have h13 := w4_b2_u3_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL2_ hW103_ hW202_ hW203_ hW222_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ hR1_
      have h14 := w4_b2_u4_C r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hL2_ hW103_ hW202_ hW203_ hW222_ hW303_ hW333_ hC1_ hC2_ hC12_ hC13_ hD02_ hD22_ hR1_
      exact exists_int_octahedral La (r1*w2) Lb (r1*w3) Lz Uz L1b U1 L2b (r2*w3+r1*w2) L3b (r2*w3+r1*w3)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25

section Layer0Fin4
variable (r0 r1 r2 r3 w0 w1 w2 w3 a b z : ℤ)
  (hr0 : 0 < r0) (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
  (hDa1_ : 0 ≤ a - (r0*(2*w2+w3-(w0+w1+w2+w3))+(r1+r2)*w2-w2*(w2+w3)))
  (hDa2_ : 0 ≤ a - (r0*(2*w1+w3-(w0+w1+w2+w3))+r1*w1-w1*(w1+w3)))
  (hDb1_ : 0 ≤ b - (r0*(w2+2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*(w2+w3)))
  (hDb2_ : 0 ≤ b - (r0*(2*w1+w2-(w0+w1+w2+w3))+r1*w1-w1*(w1+w2)))
  (hDz1_ : 0 ≤ z - (r0*(w1+2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*(w1+w3)))
  (hDz2_ : 0 ≤ z - (r0*(w1+2*w2-(w0+w1+w2+w3))+(r1+r2)*w2-w2*(w1+w2)))
  (hD11_ : 0 ≤ a + b - (r0*(2*w1-(w0+w1+w2+w3))+r1*w1-w1*w1))
  (hD12_ : 0 ≤ a + b - (r0*(2*(w2+w3)-(w0+w1+w2+w3))+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)))
  (hD21_ : 0 ≤ a + z - (r0*(2*w2-(w0+w1+w2+w3))+(r1+r2)*w2-w2*w2))
  (hD22_ : 0 ≤ a + z - (r0*(2*(w1+w3)-(w0+w1+w2+w3))+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)))
  (hD31_ : 0 ≤ b + z - (r0*(2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*w3))
  (hD32_ : 0 ≤ b + z - (r0*(2*(w1+w2)-(w0+w1+w2+w3))+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)))
  (hUaS_ : 0 ≤ w1*w2 - a)
  (hUbS_ : 0 ≤ w1*w3 - b)
  (hUzS_ : 0 ≤ w2*w3 - z)
  (hW101_ : 0 ≤ (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW102_ : 0 ≤ (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hW103_ : 0 ≤ (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3))
  (hC1_ : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0))
  (hC2_ : 0 ≤ r0*w0+w2*(w1+w2+w3-r1-r2-r0))
  (hC12_ : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0))
  (hC13_ : 0 ≤ r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0))

include hr0 hw0 hw1 hw2 hw3 hDb1_ hDz1_ hD31_ hUbS_ hUzS_ hW103_ in
private theorem layer0_0free_ff (b3 c1b c2b c3b : Bool) :
    0 ≤ r0 * ((w0 + w1 + w2 + w3)
        - ((if false then w1 else 0) + (if false then w2 else 0) + (if b3 then w3 else 0))
        - ((if c1b then w1 else 0) + (if c2b then w2 else 0) + (if c3b then w3 else 0)))
      + (if false then (if c1b then w1*w1 - r1*w1 + a + b else 0)
                  + (if c2b then w1*w2 - a else 0) + (if c3b then w1*w3 - b else 0) else 0)
      + (if false then (if c1b then w1*w2 - a else 0)
                  + (if c2b then w2*w2 - (r1+r2)*w2 + a + z else 0) + (if c3b then w2*w3 - z else 0) else 0)
      + (if b3 then (if c1b then w1*w3 - b else 0)
                  + (if c2b then w2*w3 - z else 0) + (if c3b then w3*w3 - (r1+r2+r3)*w3 + b + z else 0) else 0) := by
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let Db1 : ℤ := b - (r0*(w2+2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*(w2+w3)); have hDb1 : 0 ≤ Db1 := hDb1_; clear hDb1_
  let Dz1 : ℤ := z - (r0*(w1+2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*(w1+w3)); have hDz1 : 0 ≤ Dz1 := hDz1_; clear hDz1_
  let D31 : ℤ := b + z - (r0*(2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*w3); have hD31 : 0 ≤ D31 := hD31_; clear hD31_
  let UbS : ℤ := w1*w3 - b; have hUbS : 0 ≤ UbS := hUbS_; clear hUbS_
  let UzS : ℤ := w2*w3 - z; have hUzS : 0 ≤ UzS := hUzS_; clear hUzS_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  cases b3 <;> cases c1b <;> cases c2b <;> cases c3b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact nonneg_eq (r0*w0+r0*w1+r0*w2+r0*w3) (by ring)
  · exact nonneg_eq (r0*w0+r0*w1+r0*w2) (by ring)
  · exact nonneg_eq (r0*w0+r0*w1+r0*w3) (by ring)
  · exact nonneg_eq (r0*w0+r0*w1) (by ring)
  · exact nonneg_eq (r0*w0+r0*w2+r0*w3) (by ring)
  · exact nonneg_eq (r0*w0+r0*w2) (by ring)
  · exact nonneg_eq (r0*w0+r0*w3) (by ring)
  · exact nonneg_eq (r0*w0) (by ring)
  · exact nonneg_eq (r0*w0+r0*w1+r0*w2) (by ring)
  · exact nonneg_eq (D31) (by dsimp only [D31];ring)
  · exact nonneg_eq (UzS+r0*w0+r0*w1) (by dsimp only [UzS];ring)
  · exact nonneg_eq (Db1) (by dsimp only [Db1];ring)
  · exact nonneg_eq (UbS+r0*w0+r0*w2) (by dsimp only [UbS];ring)
  · exact nonneg_eq (Dz1) (by dsimp only [Dz1];ring)
  · exact nonneg_eq (UbS+UzS+r0*w0) (by dsimp only [UbS,UzS];ring)
  · exact nonneg_eq (W103) (by dsimp only [W103];ring)

include hr0 hw0 hw1 hw3 hDa1_ hDb1_ hDz2_ hD12_ hD21_ hUaS_ hUbS_ hUzS_ hW102_ hW103_ hC2_ in
private theorem layer0_0free_ft (b3 c1b c2b c3b : Bool) :
    0 ≤ r0 * ((w0 + w1 + w2 + w3)
        - ((if false then w1 else 0) + (if true then w2 else 0) + (if b3 then w3 else 0))
        - ((if c1b then w1 else 0) + (if c2b then w2 else 0) + (if c3b then w3 else 0)))
      + (if false then (if c1b then w1*w1 - r1*w1 + a + b else 0)
                  + (if c2b then w1*w2 - a else 0) + (if c3b then w1*w3 - b else 0) else 0)
      + (if true then (if c1b then w1*w2 - a else 0)
                  + (if c2b then w2*w2 - (r1+r2)*w2 + a + z else 0) + (if c3b then w2*w3 - z else 0) else 0)
      + (if b3 then (if c1b then w1*w3 - b else 0)
                  + (if c2b then w2*w3 - z else 0) + (if c3b then w3*w3 - (r1+r2+r3)*w3 + b + z else 0) else 0) := by
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw1_ : 0 ≤ w1 := le_of_lt hw1; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let Da1 : ℤ := a - (r0*(2*w2+w3-(w0+w1+w2+w3))+(r1+r2)*w2-w2*(w2+w3)); have hDa1 : 0 ≤ Da1 := hDa1_; clear hDa1_
  let Db1 : ℤ := b - (r0*(w2+2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*(w2+w3)); have hDb1 : 0 ≤ Db1 := hDb1_; clear hDb1_
  let Dz2 : ℤ := z - (r0*(w1+2*w2-(w0+w1+w2+w3))+(r1+r2)*w2-w2*(w1+w2)); have hDz2 : 0 ≤ Dz2 := hDz2_; clear hDz2_
  let D12 : ℤ := a + b - (r0*(2*(w2+w3)-(w0+w1+w2+w3))+(r1+r2)*w2+(r1+r2+r3)*w3-(w2+w3)*(w2+w3)); have hD12 : 0 ≤ D12 := hD12_; clear hD12_
  let D21 : ℤ := a + z - (r0*(2*w2-(w0+w1+w2+w3))+(r1+r2)*w2-w2*w2); have hD21 : 0 ≤ D21 := hD21_; clear hD21_
  let UaS : ℤ := w1*w2 - a; have hUaS : 0 ≤ UaS := hUaS_; clear hUaS_
  let UbS : ℤ := w1*w3 - b; have hUbS : 0 ≤ UbS := hUbS_; clear hUbS_
  let UzS : ℤ := w2*w3 - z; have hUzS : 0 ≤ UzS := hUzS_; clear hUzS_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  cases b3 <;> cases c1b <;> cases c2b <;> cases c3b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact nonneg_eq (r0*w0+r0*w1+r0*w3) (by ring)
  · exact nonneg_eq (UzS+r0*w0+r0*w1) (by dsimp only [UzS];ring)
  · exact nonneg_eq (D21) (by dsimp only [D21];ring)
  · exact nonneg_eq (Da1) (by dsimp only [Da1];ring)
  · exact nonneg_eq (UaS+r0*w0+r0*w3) (by dsimp only [UaS];ring)
  · exact nonneg_eq (UaS+UzS+r0*w0) (by dsimp only [UaS,UzS];ring)
  · exact nonneg_eq (Dz2) (by dsimp only [Dz2];ring)
  · exact nonneg_eq (C2) (by dsimp only [C2];ring)
  · exact nonneg_eq (r0*w0+r0*w1) (by ring)
  · exact nonneg_eq (Db1) (by dsimp only [Db1];ring)
  · exact nonneg_eq (Da1) (by dsimp only [Da1];ring)
  · exact nonneg_eq (D12) (by dsimp only [D12];ring)
  · exact nonneg_eq (UaS+UbS+r0*w0) (by dsimp only [UaS,UbS];ring)
  · exact nonneg_eq (UaS+W103) (by dsimp only [UaS,W103];ring)
  · exact nonneg_eq (UbS+C2) (by dsimp only [C2,UbS];ring)
  · exact nonneg_eq (W102) (by dsimp only [W102];ring)

include hr0 hw0 hw2 hw3 hDa2_ hDb2_ hDz1_ hD11_ hD22_ hUaS_ hUbS_ hUzS_ hW103_ hC1_ hC13_ in
private theorem layer0_0free_tf (b3 c1b c2b c3b : Bool) :
    0 ≤ r0 * ((w0 + w1 + w2 + w3)
        - ((if true then w1 else 0) + (if false then w2 else 0) + (if b3 then w3 else 0))
        - ((if c1b then w1 else 0) + (if c2b then w2 else 0) + (if c3b then w3 else 0)))
      + (if true then (if c1b then w1*w1 - r1*w1 + a + b else 0)
                  + (if c2b then w1*w2 - a else 0) + (if c3b then w1*w3 - b else 0) else 0)
      + (if false then (if c1b then w1*w2 - a else 0)
                  + (if c2b then w2*w2 - (r1+r2)*w2 + a + z else 0) + (if c3b then w2*w3 - z else 0) else 0)
      + (if b3 then (if c1b then w1*w3 - b else 0)
                  + (if c2b then w2*w3 - z else 0) + (if c3b then w3*w3 - (r1+r2+r3)*w3 + b + z else 0) else 0) := by
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw2_ : 0 ≤ w2 := le_of_lt hw2; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let Da2 : ℤ := a - (r0*(2*w1+w3-(w0+w1+w2+w3))+r1*w1-w1*(w1+w3)); have hDa2 : 0 ≤ Da2 := hDa2_; clear hDa2_
  let Db2 : ℤ := b - (r0*(2*w1+w2-(w0+w1+w2+w3))+r1*w1-w1*(w1+w2)); have hDb2 : 0 ≤ Db2 := hDb2_; clear hDb2_
  let Dz1 : ℤ := z - (r0*(w1+2*w3-(w0+w1+w2+w3))+(r1+r2+r3)*w3-w3*(w1+w3)); have hDz1 : 0 ≤ Dz1 := hDz1_; clear hDz1_
  let D11 : ℤ := a + b - (r0*(2*w1-(w0+w1+w2+w3))+r1*w1-w1*w1); have hD11 : 0 ≤ D11 := hD11_; clear hD11_
  let D22 : ℤ := a + z - (r0*(2*(w1+w3)-(w0+w1+w2+w3))+r1*w1+(r1+r2+r3)*w3-(w1+w3)*(w1+w3)); have hD22 : 0 ≤ D22 := hD22_; clear hD22_
  let UaS : ℤ := w1*w2 - a; have hUaS : 0 ≤ UaS := hUaS_; clear hUaS_
  let UbS : ℤ := w1*w3 - b; have hUbS : 0 ≤ UbS := hUbS_; clear hUbS_
  let UzS : ℤ := w2*w3 - z; have hUzS : 0 ≤ UzS := hUzS_; clear hUzS_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  cases b3 <;> cases c1b <;> cases c2b <;> cases c3b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact nonneg_eq (r0*w0+r0*w2+r0*w3) (by ring)
  · exact nonneg_eq (UbS+r0*w0+r0*w2) (by dsimp only [UbS];ring)
  · exact nonneg_eq (UaS+r0*w0+r0*w3) (by dsimp only [UaS];ring)
  · exact nonneg_eq (UaS+UbS+r0*w0) (by dsimp only [UaS,UbS];ring)
  · exact nonneg_eq (D11) (by dsimp only [D11];ring)
  · exact nonneg_eq (Da2) (by dsimp only [Da2];ring)
  · exact nonneg_eq (Db2) (by dsimp only [Db2];ring)
  · exact nonneg_eq (C1) (by dsimp only [C1];ring)
  · exact nonneg_eq (r0*w0+r0*w2) (by ring)
  · exact nonneg_eq (Dz1) (by dsimp only [Dz1];ring)
  · exact nonneg_eq (UaS+UzS+r0*w0) (by dsimp only [UaS,UzS];ring)
  · exact nonneg_eq (UaS+W103) (by dsimp only [UaS,W103];ring)
  · exact nonneg_eq (Da2) (by dsimp only [Da2];ring)
  · exact nonneg_eq (D22) (by dsimp only [D22];ring)
  · exact nonneg_eq (UzS+C1) (by dsimp only [C1,UzS];ring)
  · exact nonneg_eq (C13) (by dsimp only [C13];ring)

include hr0 hw0 hw3 hDb2_ hDz2_ hD32_ hUbS_ hUzS_ hW101_ hW102_ hW103_ hC1_ hC2_ hC12_ hC13_ in
private theorem layer0_0free_tt (b3 c1b c2b c3b : Bool) :
    0 ≤ r0 * ((w0 + w1 + w2 + w3)
        - ((if true then w1 else 0) + (if true then w2 else 0) + (if b3 then w3 else 0))
        - ((if c1b then w1 else 0) + (if c2b then w2 else 0) + (if c3b then w3 else 0)))
      + (if true then (if c1b then w1*w1 - r1*w1 + a + b else 0)
                  + (if c2b then w1*w2 - a else 0) + (if c3b then w1*w3 - b else 0) else 0)
      + (if true then (if c1b then w1*w2 - a else 0)
                  + (if c2b then w2*w2 - (r1+r2)*w2 + a + z else 0) + (if c3b then w2*w3 - z else 0) else 0)
      + (if b3 then (if c1b then w1*w3 - b else 0)
                  + (if c2b then w2*w3 - z else 0) + (if c3b then w3*w3 - (r1+r2+r3)*w3 + b + z else 0) else 0) := by
  have hr0_ : 0 ≤ r0 := le_of_lt hr0; have hw0_ : 0 ≤ w0 := le_of_lt hw0; have hw3_ : 0 ≤ w3 := le_of_lt hw3
  let Db2 : ℤ := b - (r0*(2*w1+w2-(w0+w1+w2+w3))+r1*w1-w1*(w1+w2)); have hDb2 : 0 ≤ Db2 := hDb2_; clear hDb2_
  let Dz2 : ℤ := z - (r0*(w1+2*w2-(w0+w1+w2+w3))+(r1+r2)*w2-w2*(w1+w2)); have hDz2 : 0 ≤ Dz2 := hDz2_; clear hDz2_
  let D32 : ℤ := b + z - (r0*(2*(w1+w2)-(w0+w1+w2+w3))+r1*w1+(r1+r2)*w2-(w1+w2)*(w1+w2)); have hD32 : 0 ≤ D32 := hD32_; clear hD32_
  let UbS : ℤ := w1*w3 - b; have hUbS : 0 ≤ UbS := hUbS_; clear hUbS_
  let UzS : ℤ := w2*w3 - z; have hUzS : 0 ≤ UzS := hUzS_; clear hUzS_
  let W101 : ℤ := (w1+w2+w3)*(0+(w1+w2+w3))+r0*(w0)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW101 : 0 ≤ W101 := hW101_; clear hW101_
  let W102 : ℤ := (w1+w2+w3)*(0+(w2+w3))+r0*(w0+w1)+r1*(w1)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW102 : 0 ≤ W102 := hW102_; clear hW102_
  let W103 : ℤ := (w1+w2+w3)*(0+w3)+r0*(w0+w1+w2)+r1*(w1+w2)+r2*(w2)-((w1+w2+w3)*(r0+r1)+r2*(w2+w3)+r3*w3); have hW103 : 0 ≤ W103 := hW103_; clear hW103_
  let C1 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0); have hC1 : 0 ≤ C1 := hC1_; clear hC1_
  let C2 : ℤ := r0*w0+w2*(w1+w2+w3-r1-r2-r0); have hC2 : 0 ≤ C2 := hC2_; clear hC2_
  let C12 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w2*(w1+w2+w3-r1-r2-r0); have hC12 : 0 ≤ C12 := hC12_; clear hC12_
  let C13 : ℤ := r0*w0+w1*(w1+w2+w3-r1-r0)+w3*(w1+w2+w3-r1-r2-r3-r0); have hC13 : 0 ≤ C13 := hC13_; clear hC13_
  cases b3 <;> cases c1b <;> cases c2b <;> cases c3b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact nonneg_eq (r0*w0+r0*w3) (by ring)
  · exact nonneg_eq (UbS+UzS+r0*w0) (by dsimp only [UbS,UzS];ring)
  · exact nonneg_eq (Dz2) (by dsimp only [Dz2];ring)
  · exact nonneg_eq (UbS+C2) (by dsimp only [C2,UbS];ring)
  · exact nonneg_eq (Db2) (by dsimp only [Db2];ring)
  · exact nonneg_eq (UzS+C1) (by dsimp only [C1,UzS];ring)
  · exact nonneg_eq (D32) (by dsimp only [D32];ring)
  · exact nonneg_eq (C12) (by dsimp only [C12];ring)
  · exact nonneg_eq (r0*w0) (by ring)
  · exact nonneg_eq (W103) (by dsimp only [W103];ring)
  · exact nonneg_eq (C2) (by dsimp only [C2];ring)
  · exact nonneg_eq (W102) (by dsimp only [W102];ring)
  · exact nonneg_eq (C1) (by dsimp only [C1];ring)
  · exact nonneg_eq (C13) (by dsimp only [C13];ring)
  · exact nonneg_eq (C12) (by dsimp only [C12];ring)
  · exact nonneg_eq (W101) (by dsimp only [W101];ring)

include hr0 hw0 hw1 hw2 hw3 hDa1_ hDa2_ hDb1_ hDb2_ hDz1_ hDz2_ hD11_ hD12_ hD21_ hD22_ hD31_ hD32_ hUaS_ hUbS_ hUzS_ hW101_ hW102_ hW103_ hC1_ hC2_ hC12_ hC13_ in
private theorem layer0_0free_fin4_bool (b1 b2 b3 c1b c2b c3b : Bool) :
    0 ≤ r0 * ((w0 + w1 + w2 + w3)
        - ((if b1 then w1 else 0) + (if b2 then w2 else 0) + (if b3 then w3 else 0))
        - ((if c1b then w1 else 0) + (if c2b then w2 else 0) + (if c3b then w3 else 0)))
      + (if b1 then (if c1b then w1*w1 - r1*w1 + a + b else 0)
                  + (if c2b then w1*w2 - a else 0) + (if c3b then w1*w3 - b else 0) else 0)
      + (if b2 then (if c1b then w1*w2 - a else 0)
                  + (if c2b then w2*w2 - (r1+r2)*w2 + a + z else 0) + (if c3b then w2*w3 - z else 0) else 0)
      + (if b3 then (if c1b then w1*w3 - b else 0)
                  + (if c2b then w2*w3 - z else 0) + (if c3b then w3*w3 - (r1+r2+r3)*w3 + b + z else 0) else 0) := by
  cases b1 <;> cases b2
  · exact layer0_0free_ff r0 r1 r2 r3 w0 w1 w2 w3 a b z hr0 hw0 hw1 hw2 hw3 hDb1_ hDz1_ hD31_ hUbS_ hUzS_ hW103_ b3 c1b c2b c3b
  · exact layer0_0free_ft r0 r1 r2 r3 w0 w1 w2 w3 a b z hr0 hw0 hw1 hw3 hDa1_ hDb1_ hDz2_ hD12_ hD21_ hUaS_ hUbS_ hUzS_ hW102_ hW103_ hC2_ b3 c1b c2b c3b
  · exact layer0_0free_tf r0 r1 r2 r3 w0 w1 w2 w3 a b z hr0 hw0 hw2 hw3 hDa2_ hDb2_ hDz1_ hD11_ hD22_ hUaS_ hUbS_ hUzS_ hW103_ hC1_ hC13_ b3 c1b c2b c3b
  · exact layer0_0free_tt r0 r1 r2 r3 w0 w1 w2 w3 a b z hr0 hw0 hw3 hDb2_ hDz2_ hD32_ hUbS_ hUzS_ hW101_ hW102_ hW103_ hC1_ hC2_ hC12_ hC13_ b3 c1b c2b c3b

end Layer0Fin4

private theorem wide4_geometry (μ : YoungDiagram)
    (r0 r1 r2 r3 w0 w1 w2 w3 : ℕ)
    (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hr3 : 1 ≤ r3)
    (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hw3 : 1 ≤ w3)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r0 ∧ p.2 < w0 + w1 + w2 + w3) ∨
      (r0 ≤ p.1 ∧ p.1 < r0 + r1 ∧ p.2 < w1 + w2 + w3) ∨
      (r0 + r1 ≤ p.1 ∧ p.1 < r0 + r1 + r2 ∧ p.2 < w2 + w3) ∨
      (r0 + r1 + r2 ≤ p.1 ∧ p.1 < r0 + r1 + r2 + r3 ∧ p.2 < w3)) :
    let c3 : ℕ := w3
    let c2 : ℕ := w2 + w3
    let c1 : ℕ := w1 + w2 + w3
    let c0 : ℕ := w0 + w1 + w2 + w3
    let A1 : ℕ := r0
    let A2 : ℕ := r0 + r1
    let A3 : ℕ := r0 + r1 + r2
    let A4 : ℕ := r0 + r1 + r2 + r3
    (∑ j ∈ Finset.range 1, μ.colLen j = A4) ∧
    (∑ j ∈ Finset.range c3, μ.colLen j = w3 * A4) ∧
    (∑ j ∈ Finset.range c2, μ.colLen j = w3 * A4 + w2 * A3) ∧
    (∑ j ∈ Finset.range c1, μ.colLen j = w3 * A4 + w2 * A3 + w1 * A2) ∧
    (∑ j ∈ Finset.range c0, μ.colLen j = w3 * A4 + w2 * A3 + w1 * A2 + w0 * A1) ∧
    (∀ a b : ℕ, (a = 0 ∨ a = A1 ∨ a = A2 ∨ a = A3) →
      {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard =
        (if a ≤ 0 then r0 * (c0 - b) else 0) +
        (if a ≤ A1 then r1 * (c1 - b) else 0) +
        (if a ≤ A2 then r2 * (c2 - b) else 0) +
        (if a ≤ A3 then r3 * (c3 - b) else 0)) := by
  classical
  intro c3 c2 c1 c0 A1 A2 A3 A4
  have hcolLen : ∀ j : ℕ, μ.colLen j =
      if j < c3 then A4 else if j < c2 then A3 else if j < c1 then A2 else if j < c0 then A1 else 0 := by
    intro j
    apply le_antisymm
    · by_contra hgt
      split_ifs at hgt with h1 h2 h3 h4
      · have := (hμ (A4, j)).mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
        dsimp only [A1, A2, A3, A4] at this; omega
      · have := (hμ (A3, j)).mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
        dsimp only [A1, A2, A3, A4, c3] at this h1; omega
      · have := (hμ (A2, j)).mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
        dsimp only [A1, A2, A3, A4, c2, c3] at this h2; omega
      · have := (hμ (A1, j)).mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
        dsimp only [A1, A2, A3, A4, c1, c2, c3] at this h3; omega
      · have := (hμ (0, j)).mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
        dsimp only [c0, c1, c2, c3] at this h4; omega
    · by_contra hlt
      split_ifs at hlt with h1 h2 h3 h4
      · have hmem : (μ.colLen j, j) ∈ μ := (hμ (μ.colLen j, j)).mpr (by
          dsimp only [A4, c3] at hlt h1
          by_cases a1 : μ.colLen j < r0
          · left; exact ⟨a1, by omega⟩
          · by_cases a2 : μ.colLen j < r0 + r1
            · right; left; exact ⟨by omega, a2, by omega⟩
            · by_cases a3 : μ.colLen j < r0 + r1 + r2
              · right; right; left; exact ⟨by omega, a3, by omega⟩
              · right; right; right; exact ⟨by omega, by omega, by omega⟩)
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
      · have hmem : (μ.colLen j, j) ∈ μ := (hμ (μ.colLen j, j)).mpr (by
          dsimp only [A3, c2] at hlt h2
          by_cases a1 : μ.colLen j < r0
          · left; exact ⟨a1, by omega⟩
          · by_cases a2 : μ.colLen j < r0 + r1
            · right; left; exact ⟨by omega, a2, by omega⟩
            · right; right; left; exact ⟨by omega, by omega, by omega⟩)
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
      · have hmem : (μ.colLen j, j) ∈ μ := (hμ (μ.colLen j, j)).mpr (by
          dsimp only [A2, c1] at hlt h3
          by_cases a1 : μ.colLen j < r0
          · left; exact ⟨a1, by omega⟩
          · right; left; exact ⟨by omega, by omega, by omega⟩)
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
      · have hmem : (μ.colLen j, j) ∈ μ := (hμ (μ.colLen j, j)).mpr (by
          dsimp only [A1, c0] at hlt h4; left; exact ⟨by omega, by omega⟩)
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega
      · omega
  have hrowLen : ∀ i : ℕ, μ.rowLen i =
      if i < A1 then c0 else if i < A2 then c1 else if i < A3 then c2 else if i < A4 then c3 else 0 := by
    intro i
    apply le_antisymm
    · by_contra hgt
      split_ifs at hgt with h1 h2 h3 h4
      · have := (hμ (i, c0)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        dsimp only [A1, c0] at this h1; omega
      · have := (hμ (i, c1)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        dsimp only [A1, A2, c1] at this h1 h2; omega
      · have := (hμ (i, c2)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        dsimp only [A1, A2, A3, c2] at this h1 h2 h3; omega
      · have := (hμ (i, c3)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        dsimp only [A1, A2, A3, A4, c3] at this h1 h2 h3 h4; omega
      · have := (hμ (i, 0)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
        dsimp only [A1, A2, A3, A4] at this h1 h2 h3 h4; omega
    · by_contra hlt
      split_ifs at hlt with h1 h2 h3 h4
      · have hmem : (i, μ.rowLen i) ∈ μ := (hμ (i, μ.rowLen i)).mpr (Or.inl ⟨by dsimp only [A1] at h1; omega, by dsimp only [c0] at hlt; omega⟩)
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; omega
      · have hmem : (i, μ.rowLen i) ∈ μ := (hμ (i, μ.rowLen i)).mpr (Or.inr (Or.inl ⟨by dsimp only [A1] at h1; omega, by dsimp only [A2] at h2; omega, by dsimp only [c1] at hlt; omega⟩))
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; omega
      · have hmem : (i, μ.rowLen i) ∈ μ := (hμ (i, μ.rowLen i)).mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [A2] at h2; omega, by dsimp only [A3] at h3; omega, by dsimp only [c2] at hlt; omega⟩)))
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; omega
      · have hmem : (i, μ.rowLen i) ∈ μ := (hμ (i, μ.rowLen i)).mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp only [A3] at h3; omega, by dsimp only [A4] at h4; omega, by dsimp only [c3] at hlt; omega⟩)))
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; omega
      · omega
  have hcol0 : ∑ j ∈ Finset.range 1, μ.colLen j = A4 := by
    rw [Finset.sum_range_one, hcolLen 0, if_pos (by dsimp only [c3]; omega)]
  have hS3 : ∑ j ∈ Finset.range c3, μ.colLen j = w3 * A4 := by
    have hcongr : ∑ j ∈ Finset.range c3, μ.colLen j = ∑ _j ∈ Finset.range c3, A4 :=
      Finset.sum_congr rfl fun j hj => by rw [hcolLen j, if_pos (Finset.mem_range.mp hj)]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hS2 : ∑ j ∈ Finset.range c2, μ.colLen j = w3 * A4 + w2 * A3 := by
    have hc2_eq : c2 = c3 + w2 := by dsimp only [c2, c3]; omega
    rw [hc2_eq, Finset.sum_range_add, hS3]; congr 1
    have hcongr : ∑ j ∈ Finset.range w2, μ.colLen (c3 + j) = ∑ _j ∈ Finset.range w2, A3 :=
      Finset.sum_congr rfl fun j hj => by
        have hlt := Finset.mem_range.mp hj
        rw [hcolLen (c3 + j), if_neg (by omega), if_pos (by dsimp only [c2, c3]; omega)]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hS1 : ∑ j ∈ Finset.range c1, μ.colLen j = w3 * A4 + w2 * A3 + w1 * A2 := by
    have hc1_eq : c1 = c2 + w1 := by dsimp only [c1, c2]; omega
    rw [hc1_eq, Finset.sum_range_add, hS2]; congr 1
    have hcongr : ∑ j ∈ Finset.range w1, μ.colLen (c2 + j) = ∑ _j ∈ Finset.range w1, A2 :=
      Finset.sum_congr rfl fun j hj => by
        have hlt := Finset.mem_range.mp hj
        rw [hcolLen (c2 + j), if_neg (by dsimp only [c2, c3]; omega),
            if_neg (by omega), if_pos (by dsimp only [c1, c2]; omega)]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hS0 : ∑ j ∈ Finset.range c0, μ.colLen j = w3 * A4 + w2 * A3 + w1 * A2 + w0 * A1 := by
    have hc0_eq : c0 = c1 + w0 := by dsimp only [c0, c1]; omega
    rw [hc0_eq, Finset.sum_range_add, hS1]; congr 1
    have hcongr : ∑ j ∈ Finset.range w0, μ.colLen (c1 + j) = ∑ _j ∈ Finset.range w0, A1 :=
      Finset.sum_congr rfl fun j hj => by
        have hlt := Finset.mem_range.mp hj
        rw [hcolLen (c1 + j), if_neg (by dsimp only [c1, c3]; omega),
            if_neg (by dsimp only [c1, c2]; omega), if_neg (by omega),
            if_pos (by dsimp only [c0, c1]; omega)]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hT_gen : ∀ a b : ℕ, {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard =
      ∑ i ∈ Finset.range A4, if a ≤ i then μ.rowLen i - b else 0 := by
    intro a b
    let S : Finset μ.Cell := Finset.univ.filter (fun x : μ.Cell => a ≤ x.val.1 ∧ b ≤ x.val.2)
    have hset : ({x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2} : Set μ.Cell) = (S : Set μ.Cell) := by
      ext x; simp [S]
    rw [hset, Set.ncard_coe_finset]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : μ.Cell => x.val.1) (t := Finset.range A4)
      (fun x _ => by
        have hx := (hμ x.val).mp x.property
        exact Finset.mem_range.mpr (by dsimp only [A4]; omega))]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hai : a ≤ i
    · rw [if_pos hai, ← Finset.card_range (μ.rowLen i - b)]
      refine Finset.card_bij (fun (x : μ.Cell) _ => x.val.2 - b) ?_ ?_ ?_
      · intro x hx
        have hxi : x.val.1 = i := (Finset.mem_filter.mp hx).2
        have hxb : b ≤ x.val.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
        have hlt : x.val.2 < μ.rowLen i := by rw [← hxi]; exact YoungDiagram.mem_iff_lt_rowLen.mp x.property
        exact Finset.mem_range.mpr (by omega)
      · intro x1 h1 x2 h2 heq
        have hxi1 : x1.val.1 = i := (Finset.mem_filter.mp h1).2
        have hxi2 : x2.val.1 = i := (Finset.mem_filter.mp h2).2
        have hxb1 : b ≤ x1.val.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
        have hxb2 : b ≤ x2.val.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
        exact Subtype.ext (Prod.ext (by omega) (by omega))
      · intro j hj
        have hjlt : j < μ.rowLen i - b := Finset.mem_range.mp hj
        have hmem : (i, b + j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        refine ⟨⟨(i, b + j), hmem⟩, ?_, by dsimp only; omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai, by dsimp only; omega⟩, rfl⟩
    · rw [if_neg hai]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => ?_)
      have hxa : a ≤ x.val.1 := (Finset.mem_filter.mp hx).2.1
      intro hxi; omega
  have hT_block : ∀ a b : ℕ, (a = 0 ∨ a = A1 ∨ a = A2 ∨ a = A3) →
      {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard =
        (if a ≤ 0 then r0 * (c0 - b) else 0) +
        (if a ≤ A1 then r1 * (c1 - b) else 0) +
        (if a ≤ A2 then r2 * (c2 - b) else 0) +
        (if a ≤ A3 then r3 * (c3 - b) else 0) := by
    intro a b ha
    rw [hT_gen a b]
    have hsplit : A4 = ((r0 + r1) + r2) + r3 := rfl
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have h0 : ∑ i ∈ Finset.range r0, (if a ≤ i then μ.rowLen i - b else 0) =
        if a ≤ 0 then r0 * (c0 - b) else 0 := by
      rcases ha with ha | ha | ha | ha <;> rw [ha]
      · rw [if_pos le_rfl]
        have hcongr : ∑ i ∈ Finset.range r0, (if 0 ≤ i then μ.rowLen i - b else 0) =
            ∑ _i ∈ Finset.range r0, (c0 - b) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [if_pos (Nat.zero_le _), hrowLen i, if_pos hlt]
        rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · rw [if_neg (by dsimp only [A1]; omega)]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; dsimp only [A1]; omega)
      · rw [if_neg (by dsimp only [A2]; omega)]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; dsimp only [A2]; omega)
      · rw [if_neg (by dsimp only [A3]; omega)]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; dsimp only [A3]; omega)
    have h1 : ∑ i ∈ Finset.range r1, (if a ≤ r0 + i then μ.rowLen (r0 + i) - b else 0) =
        if a ≤ A1 then r1 * (c1 - b) else 0 := by
      rcases ha with ha | ha | ha | ha <;> rw [ha]
      · rw [if_pos (Nat.zero_le _)]
        have hcongr : ∑ i ∈ Finset.range r1, (if 0 ≤ r0 + i then μ.rowLen (r0 + i) - b else 0) =
            ∑ _i ∈ Finset.range r1, (c1 - b) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [if_pos (Nat.zero_le _), hrowLen (r0 + i), if_neg (by dsimp only [A1]; omega), if_pos (by dsimp only [A2]; omega)]
        rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · rw [if_pos le_rfl]
        have hcongr : ∑ i ∈ Finset.range r1, (if A1 ≤ r0 + i then μ.rowLen (r0 + i) - b else 0) =
            ∑ _i ∈ Finset.range r1, (c1 - b) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [if_pos (by dsimp only [A1]; omega), hrowLen (r0 + i), if_neg (by dsimp only [A1]; omega), if_pos (by dsimp only [A2]; omega)]
        rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · rw [if_neg (by dsimp only [A1, A2]; omega)]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; dsimp only [A2]; omega)
      · rw [if_neg (by dsimp only [A1, A3]; omega)]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; dsimp only [A3]; omega)
    have h2 : ∑ i ∈ Finset.range r2, (if a ≤ r0 + r1 + i then μ.rowLen (r0 + r1 + i) - b else 0) =
        if a ≤ A2 then r2 * (c2 - b) else 0 := by
      rcases ha with ha | ha | ha | ha <;> rw [ha]
      · rw [if_pos (Nat.zero_le _)]
        have hcongr : ∑ i ∈ Finset.range r2, (if 0 ≤ r0 + r1 + i then μ.rowLen (r0 + r1 + i) - b else 0) =
            ∑ _i ∈ Finset.range r2, (c2 - b) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [if_pos (Nat.zero_le _), hrowLen (r0 + r1 + i), if_neg (by dsimp only [A1]; omega),
                if_neg (by dsimp only [A2]; omega), if_pos (by dsimp only [A3]; omega)]
        rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · rw [if_pos (by dsimp only [A1, A2]; omega)]
        have hcongr : ∑ i ∈ Finset.range r2, (if A1 ≤ r0 + r1 + i then μ.rowLen (r0 + r1 + i) - b else 0) =
            ∑ _i ∈ Finset.range r2, (c2 - b) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [if_pos (by dsimp only [A1]; omega), hrowLen (r0 + r1 + i), if_neg (by dsimp only [A1]; omega),
                if_neg (by dsimp only [A2]; omega), if_pos (by dsimp only [A3]; omega)]
        rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · rw [if_pos le_rfl]
        have hcongr : ∑ i ∈ Finset.range r2, (if A2 ≤ r0 + r1 + i then μ.rowLen (r0 + r1 + i) - b else 0) =
            ∑ _i ∈ Finset.range r2, (c2 - b) :=
          Finset.sum_congr rfl fun i hi => by
            have hlt := Finset.mem_range.mp hi
            rw [if_pos (by dsimp only [A2]; omega), hrowLen (r0 + r1 + i), if_neg (by dsimp only [A1]; omega),
                if_neg (by dsimp only [A2]; omega), if_pos (by dsimp only [A3]; omega)]
        rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · rw [if_neg (by dsimp only [A2, A3]; omega)]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; dsimp only [A3]; omega)
    have h3 : ∑ i ∈ Finset.range r3, (if a ≤ r0 + r1 + r2 + i then μ.rowLen (r0 + r1 + r2 + i) - b else 0) =
        if a ≤ A3 then r3 * (c3 - b) else 0 := by
      have ha3 : a ≤ A3 := by rcases ha with ha | ha | ha | ha <;> rw [ha] <;> dsimp only [A1, A2, A3] <;> omega
      rw [if_pos ha3]
      have hcongr : ∑ i ∈ Finset.range r3, (if a ≤ r0 + r1 + r2 + i then μ.rowLen (r0 + r1 + r2 + i) - b else 0) =
          ∑ _i ∈ Finset.range r3, (c3 - b) :=
        Finset.sum_congr rfl fun i hi => by
          have hlt := Finset.mem_range.mp hi
          rw [if_pos (by dsimp only [A3] at ha3; omega), hrowLen (r0 + r1 + r2 + i),
              if_neg (by dsimp only [A1]; omega), if_neg (by dsimp only [A2]; omega),
              if_neg (by dsimp only [A3]; omega), if_pos (by dsimp only [A4]; omega)]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [h0, h1, h2, h3]
  exact ⟨hcol0, hS3, hS2, hS1, hS0, hT_block⟩

private theorem wide4_hW_cuts_1 (μ : YoungDiagram)
    (r0 r1 r2 r3 w0 w1 w2 w3 : ℕ)
    (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (_hr2 : 1 ≤ r2) (_hr3 : 1 ≤ r3)
    (hwide : ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
      k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard)
    (_hS3 : ∑ j ∈ Finset.range w3, μ.colLen j = w3 * (r0 + r1 + r2 + r3))
    (hS2 : ∑ j ∈ Finset.range (w2 + w3), μ.colLen j = w3 * (r0 + r1 + r2 + r3) + w2 * (r0 + r1 + r2))
    (hS1 : ∑ j ∈ Finset.range (w1 + w2 + w3), μ.colLen j = w3 * (r0 + r1 + r2 + r3) + w2 * (r0 + r1 + r2) + w1 * (r0 + r1))
    (hS0 : ∑ j ∈ Finset.range (w0 + w1 + w2 + w3), μ.colLen j = w3 * (r0 + r1 + r2 + r3) + w2 * (r0 + r1 + r2) + w1 * (r0 + r1) + w0 * r0)
    (hT_block : ∀ a b : ℕ, (a = 0 ∨ a = r0 ∨ a = r0 + r1 ∨ a = r0 + r1 + r2) →
      {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard =
        (if a ≤ 0 then r0 * (w0 + w1 + w2 + w3 - b) else 0) +
        (if a ≤ r0 then r1 * (w1 + w2 + w3 - b) else 0) +
        (if a ≤ r0 + r1 then r2 * (w2 + w3 - b) else 0) +
        (if a ≤ r0 + r1 + r2 then r3 * (w3 - b) else 0)) :
    let r0z : ℤ := r0; let r1z : ℤ := r1; let r2z : ℤ := r2; let r3z : ℤ := r3
    let w0z : ℤ := w0; let w1z : ℤ := w1; let w2z : ℤ := w2; let w3z : ℤ := w3
    (0 ≤ (w0z+w1z+w2z+w3z)*(0+(w2z+w3z))+r0z*(w0z+w1z)+r1z*(w1z)-((w0z+w1z+w2z+w3z)*r0z+r1z*(w1z+w2z+w3z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*(0+(w1z+w2z+w3z))+r0z*(w0z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*(0+(w2z+w3z))+r0z*(w0z+w1z)+r1z*(w1z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*(0+w3z)+r0z*(w0z+w1z+w2z)+r1z*(w1z+w2z)+r2z*(w2z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*(r0z+(w1z+w2z+w3z))-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*(r0z+(w2z+w3z))+r1z*(w1z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*(r0z+w3z)+r1z*(w1z+w2z)+r2z*(w2z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*((r0z+r1z)+(w2z+w3z))-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w1z+w2z+w3z)*((r0z+r1z)+w3z)+r2z*(w2z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z)) ∧ (0 ≤ (w2z+w3z)*(0+(w2z+w3z))+r0z*(w0z+w1z)+r1z*(w1z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z)) := by
  intro r0z r1z r2z r3z w0z w1z w2z w3z
  have hW002z : 0 ≤ (w0z+w1z+w2z+w3z)*(0+(w2z+w3z))+r0z*(w0z+w1z)+r1z*(w1z)-((w0z+w1z+w2z+w3z)*r0z+r1z*(w1z+w2z+w3z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w0 + w1 + w2 + w3) 0 (w2 + w3)
    rw [hS0, hT_block 0 (w2 + w3) (Or.inl rfl)] at h
    have hi0 : 0 ≤ 0 := by omega
    have hc0 : (w0 + w1 + w2 + w3) - (w2 + w3) = w0 + w1 := by omega
    have hi1 : 0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - (w2 + w3) = w1 := by omega
    have hc2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have hc3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_pos hi0, hc0, if_pos hi1, hc1, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW101z : 0 ≤ (w1z+w2z+w3z)*(0+(w1z+w2z+w3z))+r0z*(w0z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) 0 (w1 + w2 + w3)
    rw [hS1, hT_block 0 (w1 + w2 + w3) (Or.inl rfl)] at h
    have hi0 : 0 ≤ 0 := by omega
    have hc0 : (w0 + w1 + w2 + w3) - (w1 + w2 + w3) = w0 := by omega
    have hc1 : (w1 + w2 + w3) - (w1 + w2 + w3) = 0 := by omega
    have hc2 : (w2 + w3) - (w1 + w2 + w3) = 0 := by omega
    have hc3 : w3 - (w1 + w2 + w3) = 0 := by omega
    rw [if_pos hi0, hc0, hc1, mul_zero, ite_self, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW102z : 0 ≤ (w1z+w2z+w3z)*(0+(w2z+w3z))+r0z*(w0z+w1z)+r1z*(w1z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) 0 (w2 + w3)
    rw [hS1, hT_block 0 (w2 + w3) (Or.inl rfl)] at h
    have hi0 : 0 ≤ 0 := by omega
    have hc0 : (w0 + w1 + w2 + w3) - (w2 + w3) = w0 + w1 := by omega
    have hi1 : 0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - (w2 + w3) = w1 := by omega
    have hc2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have hc3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_pos hi0, hc0, if_pos hi1, hc1, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW103z : 0 ≤ (w1z+w2z+w3z)*(0+w3z)+r0z*(w0z+w1z+w2z)+r1z*(w1z+w2z)+r2z*(w2z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) 0 w3
    rw [hS1, hT_block 0 w3 (Or.inl rfl)] at h
    have hi0 : 0 ≤ 0 := by omega
    have hc0 : (w0 + w1 + w2 + w3) - w3 = w0 + w1 + w2 := by omega
    have hi1 : 0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - w3 = w1 + w2 := by omega
    have hi2 : 0 ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_pos hi0, hc0, if_pos hi1, hc1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW111z : 0 ≤ (w1z+w2z+w3z)*(r0z+(w1z+w2z+w3z))-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) r0 (w1 + w2 + w3)
    rw [hS1, hT_block r0 (w1 + w2 + w3) (Or.inr (Or.inl rfl))] at h
    have hi0 : ¬ r0 ≤ 0 := by omega
    have hc1 : (w1 + w2 + w3) - (w1 + w2 + w3) = 0 := by omega
    have hc2 : (w2 + w3) - (w1 + w2 + w3) = 0 := by omega
    have hc3 : w3 - (w1 + w2 + w3) = 0 := by omega
    rw [if_neg hi0, hc1, mul_zero, ite_self, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW112z : 0 ≤ (w1z+w2z+w3z)*(r0z+(w2z+w3z))+r1z*(w1z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) r0 (w2 + w3)
    rw [hS1, hT_block r0 (w2 + w3) (Or.inr (Or.inl rfl))] at h
    have hi0 : ¬ r0 ≤ 0 := by omega
    have hi1 : r0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - (w2 + w3) = w1 := by omega
    have hc2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have hc3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_neg hi0, if_pos hi1, hc1, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW113z : 0 ≤ (w1z+w2z+w3z)*(r0z+w3z)+r1z*(w1z+w2z)+r2z*(w2z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) r0 w3
    rw [hS1, hT_block r0 w3 (Or.inr (Or.inl rfl))] at h
    have hi0 : ¬ r0 ≤ 0 := by omega
    have hi1 : r0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - w3 = w1 + w2 := by omega
    have hi2 : r0 ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_pos hi1, hc1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW122z : 0 ≤ (w1z+w2z+w3z)*((r0z+r1z)+(w2z+w3z))-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) (r0 + r1) (w2 + w3)
    rw [hS1, hT_block (r0 + r1) (w2 + w3) (Or.inr (Or.inr (Or.inl rfl)))] at h
    have hi0 : ¬ (r0 + r1) ≤ 0 := by omega
    have hi1 : ¬ (r0 + r1) ≤ r0 := by omega
    have hc2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have hc3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_neg hi0, if_neg hi1, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW123z : 0 ≤ (w1z+w2z+w3z)*((r0z+r1z)+w3z)+r2z*(w2z)-((w1z+w2z+w3z)*(r0z+r1z)+r2z*(w2z+w3z)+r3z*w3z) := by
    have h := hwide (w1 + w2 + w3) (r0 + r1) w3
    rw [hS1, hT_block (r0 + r1) w3 (Or.inr (Or.inr (Or.inl rfl)))] at h
    have hi0 : ¬ (r0 + r1) ≤ 0 := by omega
    have hi1 : ¬ (r0 + r1) ≤ r0 := by omega
    have hi2 : (r0 + r1) ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_neg hi1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW202z : 0 ≤ (w2z+w3z)*(0+(w2z+w3z))+r0z*(w0z+w1z)+r1z*(w1z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z) := by
    have h := hwide (w2 + w3) 0 (w2 + w3)
    rw [hS2, hT_block 0 (w2 + w3) (Or.inl rfl)] at h
    have hi0 : 0 ≤ 0 := by omega
    have hc0 : (w0 + w1 + w2 + w3) - (w2 + w3) = w0 + w1 := by omega
    have hi1 : 0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - (w2 + w3) = w1 := by omega
    have hc2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have hc3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_pos hi0, hc0, if_pos hi1, hc1, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  exact ⟨hW002z, hW101z, hW102z, hW103z, hW111z, hW112z, hW113z, hW122z, hW123z, hW202z⟩

private theorem wide4_hW_cuts_2 (μ : YoungDiagram)
    (r0 r1 r2 r3 w0 w1 w2 w3 : ℕ)
    (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (_hr3 : 1 ≤ r3)
    (hwide : ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
      k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard)
    (hS3 : ∑ j ∈ Finset.range w3, μ.colLen j = w3 * (r0 + r1 + r2 + r3))
    (hS2 : ∑ j ∈ Finset.range (w2 + w3), μ.colLen j = w3 * (r0 + r1 + r2 + r3) + w2 * (r0 + r1 + r2))
    (_hS1 : ∑ j ∈ Finset.range (w1 + w2 + w3), μ.colLen j = w3 * (r0 + r1 + r2 + r3) + w2 * (r0 + r1 + r2) + w1 * (r0 + r1))
    (_hS0 : ∑ j ∈ Finset.range (w0 + w1 + w2 + w3), μ.colLen j = w3 * (r0 + r1 + r2 + r3) + w2 * (r0 + r1 + r2) + w1 * (r0 + r1) + w0 * r0)
    (hT_block : ∀ a b : ℕ, (a = 0 ∨ a = r0 ∨ a = r0 + r1 ∨ a = r0 + r1 + r2) →
      {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard =
        (if a ≤ 0 then r0 * (w0 + w1 + w2 + w3 - b) else 0) +
        (if a ≤ r0 then r1 * (w1 + w2 + w3 - b) else 0) +
        (if a ≤ r0 + r1 then r2 * (w2 + w3 - b) else 0) +
        (if a ≤ r0 + r1 + r2 then r3 * (w3 - b) else 0)) :
    let r0z : ℤ := r0; let r1z : ℤ := r1; let r2z : ℤ := r2; let r3z : ℤ := r3
    let w0z : ℤ := w0; let w1z : ℤ := w1; let w2z : ℤ := w2; let w3z : ℤ := w3
    (0 ≤ (w2z+w3z)*(0+w3z)+r0z*(w0z+w1z+w2z)+r1z*(w1z+w2z)+r2z*(w2z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z)) ∧ (0 ≤ (w2z+w3z)*(r0z+(w2z+w3z))+r1z*(w1z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z)) ∧ (0 ≤ (w2z+w3z)*(r0z+w3z)+r1z*(w1z+w2z)+r2z*(w2z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z)) ∧ (0 ≤ (w2z+w3z)*((r0z+r1z)+(w2z+w3z))-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z)) ∧ (0 ≤ (w2z+w3z)*((r0z+r1z)+w3z)+r2z*(w2z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z)) ∧ (0 ≤ (w2z+w3z)*((r0z+r1z+r2z)+w3z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z)) ∧ (0 ≤ w3z*(0+w3z)+r0z*(w0z+w1z+w2z)+r1z*(w1z+w2z)+r2z*(w2z)-(w3z*(r0z+r1z+r2z+r3z))) ∧ (0 ≤ w3z*(r0z+w3z)+r1z*(w1z+w2z)+r2z*(w2z)-(w3z*(r0z+r1z+r2z+r3z))) ∧ (0 ≤ w3z*((r0z+r1z)+w3z)+r2z*(w2z)-(w3z*(r0z+r1z+r2z+r3z))) ∧ (0 ≤ w3z*((r0z+r1z+r2z)+w3z)-(w3z*(r0z+r1z+r2z+r3z))) := by
  intro r0z r1z r2z r3z w0z w1z w2z w3z
  have hW203z : 0 ≤ (w2z+w3z)*(0+w3z)+r0z*(w0z+w1z+w2z)+r1z*(w1z+w2z)+r2z*(w2z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z) := by
    have h := hwide (w2 + w3) 0 w3
    rw [hS2, hT_block 0 w3 (Or.inl rfl)] at h
    have hi0 : 0 ≤ 0 := by omega
    have hc0 : (w0 + w1 + w2 + w3) - w3 = w0 + w1 + w2 := by omega
    have hi1 : 0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - w3 = w1 + w2 := by omega
    have hi2 : 0 ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_pos hi0, hc0, if_pos hi1, hc1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW212z : 0 ≤ (w2z+w3z)*(r0z+(w2z+w3z))+r1z*(w1z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z) := by
    have h := hwide (w2 + w3) r0 (w2 + w3)
    rw [hS2, hT_block r0 (w2 + w3) (Or.inr (Or.inl rfl))] at h
    have hi0 : ¬ r0 ≤ 0 := by omega
    have hi1 : r0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - (w2 + w3) = w1 := by omega
    have hc2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have hc3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_neg hi0, if_pos hi1, hc1, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW213z : 0 ≤ (w2z+w3z)*(r0z+w3z)+r1z*(w1z+w2z)+r2z*(w2z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z) := by
    have h := hwide (w2 + w3) r0 w3
    rw [hS2, hT_block r0 w3 (Or.inr (Or.inl rfl))] at h
    have hi0 : ¬ r0 ≤ 0 := by omega
    have hi1 : r0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - w3 = w1 + w2 := by omega
    have hi2 : r0 ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_pos hi1, hc1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW222z : 0 ≤ (w2z+w3z)*((r0z+r1z)+(w2z+w3z))-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z) := by
    have h := hwide (w2 + w3) (r0 + r1) (w2 + w3)
    rw [hS2, hT_block (r0 + r1) (w2 + w3) (Or.inr (Or.inr (Or.inl rfl)))] at h
    have hi0 : ¬ (r0 + r1) ≤ 0 := by omega
    have hi1 : ¬ (r0 + r1) ≤ r0 := by omega
    have hc2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have hc3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_neg hi0, if_neg hi1, hc2, mul_zero, ite_self, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW223z : 0 ≤ (w2z+w3z)*((r0z+r1z)+w3z)+r2z*(w2z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z) := by
    have h := hwide (w2 + w3) (r0 + r1) w3
    rw [hS2, hT_block (r0 + r1) w3 (Or.inr (Or.inr (Or.inl rfl)))] at h
    have hi0 : ¬ (r0 + r1) ≤ 0 := by omega
    have hi1 : ¬ (r0 + r1) ≤ r0 := by omega
    have hi2 : (r0 + r1) ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_neg hi1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW233z : 0 ≤ (w2z+w3z)*((r0z+r1z+r2z)+w3z)-((w2z+w3z)*(r0z+r1z+r2z)+r3z*w3z) := by
    have h := hwide (w2 + w3) (r0 + r1 + r2) w3
    rw [hS2, hT_block (r0 + r1 + r2) w3 (Or.inr (Or.inr (Or.inr rfl)))] at h
    have hi0 : ¬ (r0 + r1 + r2) ≤ 0 := by omega
    have hi1 : ¬ (r0 + r1 + r2) ≤ r0 := by omega
    have hi2 : ¬ (r0 + r1 + r2) ≤ (r0 + r1) := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_neg hi1, if_neg hi2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW303z : 0 ≤ w3z*(0+w3z)+r0z*(w0z+w1z+w2z)+r1z*(w1z+w2z)+r2z*(w2z)-(w3z*(r0z+r1z+r2z+r3z)) := by
    have h := hwide w3 0 w3
    rw [hS3, hT_block 0 w3 (Or.inl rfl)] at h
    have hi0 : 0 ≤ 0 := by omega
    have hc0 : (w0 + w1 + w2 + w3) - w3 = w0 + w1 + w2 := by omega
    have hi1 : 0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - w3 = w1 + w2 := by omega
    have hi2 : 0 ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_pos hi0, hc0, if_pos hi1, hc1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW313z : 0 ≤ w3z*(r0z+w3z)+r1z*(w1z+w2z)+r2z*(w2z)-(w3z*(r0z+r1z+r2z+r3z)) := by
    have h := hwide w3 r0 w3
    rw [hS3, hT_block r0 w3 (Or.inr (Or.inl rfl))] at h
    have hi0 : ¬ r0 ≤ 0 := by omega
    have hi1 : r0 ≤ r0 := by omega
    have hc1 : (w1 + w2 + w3) - w3 = w1 + w2 := by omega
    have hi2 : r0 ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_pos hi1, hc1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW323z : 0 ≤ w3z*((r0z+r1z)+w3z)+r2z*(w2z)-(w3z*(r0z+r1z+r2z+r3z)) := by
    have h := hwide w3 (r0 + r1) w3
    rw [hS3, hT_block (r0 + r1) w3 (Or.inr (Or.inr (Or.inl rfl)))] at h
    have hi0 : ¬ (r0 + r1) ≤ 0 := by omega
    have hi1 : ¬ (r0 + r1) ≤ r0 := by omega
    have hi2 : (r0 + r1) ≤ (r0 + r1) := by omega
    have hc2 : (w2 + w3) - w3 = w2 := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_neg hi1, if_pos hi2, hc2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  have hW333z : 0 ≤ w3z*((r0z+r1z+r2z)+w3z)-(w3z*(r0z+r1z+r2z+r3z)) := by
    have h := hwide w3 (r0 + r1 + r2) w3
    rw [hS3, hT_block (r0 + r1 + r2) w3 (Or.inr (Or.inr (Or.inr rfl)))] at h
    have hi0 : ¬ (r0 + r1 + r2) ≤ 0 := by omega
    have hi1 : ¬ (r0 + r1 + r2) ≤ r0 := by omega
    have hi2 : ¬ (r0 + r1 + r2) ≤ (r0 + r1) := by omega
    have hc3 : w3 - w3 = 0 := by omega
    rw [if_neg hi0, if_neg hi1, if_neg hi2, hc3, mul_zero, ite_self] at h
    have hz := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
    push_cast at hz
    exact nonneg_of_eq hz (by dsimp only [r0z, r1z, r2z, r3z, w0z, w1z, w2z, w3z]; ring)
  exact ⟨hW203z, hW212z, hW213z, hW222z, hW223z, hW233z, hW303z, hW313z, hW323z, hW333z⟩

private theorem wide4_mem_blocks (μ : YoungDiagram) (r0 r1 r2 r3 w0 w1 w2 w3 : ℕ)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r0 ∧ p.2 < w0 + w1 + w2 + w3) ∨
      (r0 ≤ p.1 ∧ p.1 < r0 + r1 ∧ p.2 < w1 + w2 + w3) ∨
      (r0 + r1 ≤ p.1 ∧ p.1 < r0 + r1 + r2 ∧ p.2 < w2 + w3) ∨
      (r0 + r1 + r2 ≤ p.1 ∧ p.1 < r0 + r1 + r2 + r3 ∧ p.2 < w3)) :
    let rNat : Fin 4 → ℕ := ![r0, r1, r2, r3]
    let wNat : Fin 4 → ℕ := ![w0, w1, w2, w3]
    ∀ p : ℕ × ℕ, p ∈ μ ↔
      ∃ i j : Fin 4, i ≤ j ∧
        (∑ a ∈ Finset.univ.filter (· < i), rNat a) ≤ p.1 ∧
        p.1 < (∑ a ∈ Finset.univ.filter (· < i), rNat a) + rNat i ∧
        (∑ b ∈ Finset.univ.filter (j < ·), wNat b) ≤ p.2 ∧
        p.2 < (∑ b ∈ Finset.univ.filter (j < ·), wNat b) + wNat j := by
  intro rNat wNat p
  rw [hμ p]
  have hro0 : ∑ a ∈ Finset.univ.filter (· < (0 : Fin 4)), rNat a = 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [rNat]
  have hro1 : ∑ a ∈ Finset.univ.filter (· < (1 : Fin 4)), rNat a = r0 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [rNat]
  have hro2 : ∑ a ∈ Finset.univ.filter (· < (2 : Fin 4)), rNat a = r0 + r1 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [rNat]
  have hro3 : ∑ a ∈ Finset.univ.filter (· < (3 : Fin 4)), rNat a = r0 + r1 + r2 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [rNat, add_assoc]
  have hco3 : ∑ b ∈ Finset.univ.filter ((3 : Fin 4) < ·), wNat b = 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [wNat]
  have hco2 : ∑ b ∈ Finset.univ.filter ((2 : Fin 4) < ·), wNat b = w3 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [wNat]
  have hco1 : ∑ b ∈ Finset.univ.filter ((1 : Fin 4) < ·), wNat b = w2 + w3 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [wNat]
  have hco0 : ∑ b ∈ Finset.univ.filter ((0 : Fin 4) < ·), wNat b = w1 + w2 + w3 := by
    rw [Finset.sum_filter, Fin.sum_univ_four]; simp [wNat, add_assoc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · by_cases p3 : p.2 < w3
      · exact ⟨0, 3, by decide, by rw [hro0]; omega, by rw [hro0]; simp [rNat]; omega, by rw [hco3]; omega, by rw [hco3]; simp [wNat]; omega⟩
      · by_cases p2 : p.2 < w2 + w3
        · exact ⟨0, 2, by decide, by rw [hro0]; omega, by rw [hro0]; simp [rNat]; omega, by rw [hco2]; omega, by rw [hco2]; simp [wNat]; omega⟩
        · by_cases p1 : p.2 < w1 + w2 + w3
          · exact ⟨0, 1, by decide, by rw [hro0]; omega, by rw [hro0]; simp [rNat]; omega, by rw [hco1]; omega, by rw [hco1]; simp [wNat]; omega⟩
          · exact ⟨0, 0, by decide, by rw [hro0]; omega, by rw [hro0]; simp [rNat]; omega, by rw [hco0]; omega, by rw [hco0]; simp [wNat]; omega⟩
    · by_cases p3 : p.2 < w3
      · exact ⟨1, 3, by decide, by rw [hro1]; omega, by rw [hro1]; simp [rNat]; omega, by rw [hco3]; omega, by rw [hco3]; simp [wNat]; omega⟩
      · by_cases p2 : p.2 < w2 + w3
        · exact ⟨1, 2, by decide, by rw [hro1]; omega, by rw [hro1]; simp [rNat]; omega, by rw [hco2]; omega, by rw [hco2]; simp [wNat]; omega⟩
        · exact ⟨1, 1, by decide, by rw [hro1]; omega, by rw [hro1]; simp [rNat]; omega, by rw [hco1]; omega, by rw [hco1]; simp [wNat]; omega⟩
    · by_cases p3 : p.2 < w3
      · exact ⟨2, 3, by decide, by rw [hro2]; omega, by rw [hro2]; simp [rNat]; omega, by rw [hco3]; omega, by rw [hco3]; simp [wNat]; omega⟩
      · exact ⟨2, 2, by decide, by rw [hro2]; omega, by rw [hro2]; simp [rNat]; omega, by rw [hco2]; omega, by rw [hco2]; simp [wNat]; omega⟩
    · exact ⟨3, 3, by decide, by rw [hro3]; omega, by rw [hro3]; simp [rNat]; omega, by rw [hco3]; omega, by rw [hco3]; simp [wNat]; omega⟩
  · rintro ⟨i, j, hij, hi1, hi2, hj1, hj2⟩
    fin_cases i <;> fin_cases j <;>
      simp [Fin.le_def, Finset.sum_filter, Fin.sum_univ_four, rNat, wNat] at hij hi1 hi2 hj1 hj2
    all_goals first
      | exact Or.inl ⟨by omega, by omega⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

private theorem wide4_assemble_coloring (μ : YoungDiagram)
    (r0 r1 r2 r3 w0 w1 w2 w3 : ℕ)
    (hL0_nat : r0 + r1 + r2 + r3 ≤ w0 + w1 + w2 + w3)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r0 ∧ p.2 < w0 + w1 + w2 + w3) ∨
      (r0 ≤ p.1 ∧ p.1 < r0 + r1 ∧ p.2 < w1 + w2 + w3) ∨
      (r0 + r1 ≤ p.1 ∧ p.1 < r0 + r1 + r2 ∧ p.2 < w2 + w3) ∨
      (r0 + r1 + r2 ≤ p.1 ∧ p.1 < r0 + r1 + r2 + r3 ∧ p.2 < w3))
    (a b z x2 : ℤ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hx2_nn : 0 ≤ x2) (hc_nn : 0 ≤ z - x2)
    (h11_nn : 0 ≤ (r1 : ℤ) * (w1 : ℤ) - a - b)
    (h22_nn : 0 ≤ (r1 : ℤ) * (w2 : ℤ) - a - (z - x2))
    (h33_nn : 0 ≤ (r1 : ℤ) * (w3 : ℤ) - b - (z - x2))
    (hx2_le_r2w2 : x2 ≤ (r2 : ℤ) * (w2 : ℤ))
    (hx2_le_r2w3 : x2 ≤ (r2 : ℤ) * (w3 : ℤ))
    (X0 : Fin 4 → Fin 4 → ℕ)
    (hX0_le : ∀ j l : Fin 4, (X0 j l : ℤ) ≤
      match j.val, l.val with
      | 0, _ => (w0 : ℤ) * (![(w0 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)] l)
      | _, 0 => (![(w0 : ℤ), (w1 : ℤ), (w2 : ℤ), (w3 : ℤ)] j) * (w0 : ℤ)
      | 1, 1 => (w1 : ℤ) * (w1 : ℤ) - (r1 : ℤ) * (w1 : ℤ) + a + b
      | 1, 2 => (w1 : ℤ) * (w2 : ℤ) - a
      | 2, 1 => (w1 : ℤ) * (w2 : ℤ) - a
      | 1, 3 => (w1 : ℤ) * (w3 : ℤ) - b
      | 3, 1 => (w1 : ℤ) * (w3 : ℤ) - b
      | 2, 2 => (w2 : ℤ) * (w2 : ℤ) - ((r1 : ℤ) + (r2 : ℤ)) * (w2 : ℤ) + a + z
      | 2, 3 => (w2 : ℤ) * (w3 : ℤ) - z
      | 3, 2 => (w2 : ℤ) * (w3 : ℤ) - z
      | 3, 3 => (w3 : ℤ) * (w3 : ℤ) - ((r1 : ℤ) + (r2 : ℤ) + (r3 : ℤ)) * (w3 : ℤ) + b + z
      | _, _ => 0)
    (hX0_row : ∀ j : Fin 4, ∑ l : Fin 4, X0 j l = r0 * (![w0, w1, w2, w3] j))
    (hX0_col : ∀ l : Fin 4, ∑ j : Fin 4, X0 j l = r0 * (![w0, w1, w2, w3] l)) :
    μ.toSimpleGraph.CDSColorable := by
  let rNat : Fin 4 → ℕ := ![r0, r1, r2, r3]
  let wNat : Fin 4 → ℕ := ![w0, w1, w2, w3]
  let X1 : Fin 4 → Fin 4 → ℕ := fun j l =>
    match j.val, l.val with
    | 1, 1 => ((r1 : ℤ) * (w1 : ℤ) - a - b).toNat
    | 1, 2 => a.toNat
    | 2, 1 => a.toNat
    | 1, 3 => b.toNat
    | 3, 1 => b.toNat
    | 2, 2 => ((r1 : ℤ) * (w2 : ℤ) - a - (z - x2)).toNat
    | 2, 3 => (z - x2).toNat
    | 3, 2 => (z - x2).toNat
    | 3, 3 => ((r1 : ℤ) * (w3 : ℤ) - b - (z - x2)).toNat
    | _, _ => 0
  let X2 : Fin 4 → Fin 4 → ℕ := fun j l =>
    match j.val, l.val with
    | 2, 2 => ((r2 : ℤ) * (w2 : ℤ) - x2).toNat
    | 2, 3 => x2.toNat
    | 3, 2 => x2.toNat
    | 3, 3 => ((r2 : ℤ) * (w3 : ℤ) - x2).toNat
    | _, _ => 0
  let X3 : Fin 4 → Fin 4 → ℕ := fun j l =>
    if j.val = 3 ∧ l.val = 3 then r3 * w3 else 0
  let X : Fin 4 → Fin 4 → Fin 4 → ℕ := fun i j l =>
    match i.val with
    | 0 => X0 j l
    | 1 => X1 j l
    | 2 => X2 j l
    | _ => X3 j l
  refine cdsColorable_of_wide_interval_matrix μ rNat wNat
    (by rw [Fin.sum_univ_four, Fin.sum_univ_four]; dsimp only [rNat, wNat]; simp; omega)
    (wide4_mem_blocks μ r0 r1 r2 r3 w0 w1 w2 w3 hμ) X ?_ ?_ ?_ ?_
  · intro i j l hbad
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases l with ⟨l, hl⟩
    simp only [Fin.lt_def] at hbad
    interval_cases i
    · omega
    · dsimp only [X, X1]
      rcases hbad with h | h
      · have hj0 : j = 0 := by omega
        subst hj0; rfl
      · have hl0 : l = 0 := by omega
        subst hl0; interval_cases j <;> rfl
    · dsimp only [X, X2]
      rcases hbad with h | h
      · interval_cases j <;> rfl
      · interval_cases l <;> interval_cases j <;> rfl
    · dsimp only [X, X3]
      exact if_neg (by omega)
  · intro i l hil
    fin_cases i
    · exact hX0_col l
    · fin_cases l <;> try (simp at hil)
      all_goals
        rw [Fin.sum_univ_four]; simp [X, X1, rNat, wNat]
        zify
        try rw [Int.toNat_of_nonneg ha0]
        try rw [Int.toNat_of_nonneg hb0]
        try rw [Int.toNat_of_nonneg hc_nn]
        try rw [Int.toNat_of_nonneg h11_nn]
        try rw [Int.toNat_of_nonneg h22_nn]
        try rw [Int.toNat_of_nonneg h33_nn]
        ring
    · fin_cases l <;> try (simp at hil)
      all_goals
        rw [Fin.sum_univ_four]; simp [X, X2, rNat, wNat]
        zify
        try rw [Int.toNat_of_nonneg hx2_nn]
        try rw [Int.toNat_of_nonneg (sub_nonneg.mpr hx2_le_r2w2)]
        try rw [Int.toNat_of_nonneg (sub_nonneg.mpr hx2_le_r2w3)]
        ring
    · fin_cases l <;> try (simp at hil)
      rw [Fin.sum_univ_four]; simp [X, X3, rNat, wNat]
  · intro i j hij
    fin_cases i
    · exact hX0_row j
    · fin_cases j <;> try (simp at hij)
      all_goals
        rw [Fin.sum_univ_four]; simp [X, X1, rNat, wNat]
        zify
        try rw [Int.toNat_of_nonneg ha0]
        try rw [Int.toNat_of_nonneg hb0]
        try rw [Int.toNat_of_nonneg hc_nn]
        try rw [Int.toNat_of_nonneg h11_nn]
        try rw [Int.toNat_of_nonneg h22_nn]
        try rw [Int.toNat_of_nonneg h33_nn]
        ring
    · fin_cases j <;> try (simp at hij)
      all_goals
        rw [Fin.sum_univ_four]; simp [X, X2, rNat, wNat]
        zify
        try rw [Int.toNat_of_nonneg hx2_nn]
        try rw [Int.toNat_of_nonneg (sub_nonneg.mpr hx2_le_r2w2)]
        try rw [Int.toNat_of_nonneg (sub_nonneg.mpr hx2_le_r2w3)]
        ring
    · fin_cases j <;> try (simp at hij)
      rw [Fin.sum_univ_four]; simp [X, X3, rNat, wNat]
  · intro j l
    rw [Fin.sum_univ_four]
    have h0 := hX0_le j l
    zify
    fin_cases j <;> fin_cases l <;> simp [X, X1, X2, X3, wNat] at h0 ⊢
    all_goals
      try rw [max_eq_left ha0]
      try rw [max_eq_left hb0]
      try rw [max_eq_left hc_nn]
      try rw [max_eq_left hx2_nn]
      try rw [max_eq_left h11_nn]
      try rw [max_eq_left h22_nn]
      try rw [max_eq_left h33_nn]
      try rw [max_eq_left (sub_nonneg.mpr hx2_le_r2w2)]
      try rw [max_eq_left (sub_nonneg.mpr hx2_le_r2w3)]
      try rw [mul_comm (w2 : ℤ) (w1 : ℤ)]
      try rw [mul_comm (w3 : ℤ) (w1 : ℤ)]
      try rw [mul_comm (w3 : ℤ) (w2 : ℤ)]
      linarith only [h0]

private theorem cdsColorable_of_wide_4step_params (μ : YoungDiagram)
    (r0 r1 r2 r3 w0 w1 w2 w3 : ℕ)
    (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hr3 : 1 ≤ r3)
    (hw0 : 1 ≤ w0) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hw3 : 1 ≤ w3)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r0 ∧ p.2 < w0 + w1 + w2 + w3) ∨
      (r0 ≤ p.1 ∧ p.1 < r0 + r1 ∧ p.2 < w1 + w2 + w3) ∨
      (r0 + r1 ≤ p.1 ∧ p.1 < r0 + r1 + r2 ∧ p.2 < w2 + w3) ∨
      (r0 + r1 + r2 ≤ p.1 ∧ p.1 < r0 + r1 + r2 + r3 ∧ p.2 < w3))
    (hwide : ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
      k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  obtain ⟨hcol0, hS3, hS2, hS1, hS0, hT_block⟩ :=
    wide4_geometry μ r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hμ
  have hL0_nat : r0 + r1 + r2 + r3 ≤ w0 + w1 + w2 + w3 := by
    have h := hwide 1 0 (w0 + w1 + w2 + w3)
    rw [hcol0, hT_block 0 (w0 + w1 + w2 + w3) (Or.inl rfl)] at h
    have h0 : (w0 + w1 + w2 + w3) - (w0 + w1 + w2 + w3) = 0 := by omega
    have h1 : (w1 + w2 + w3) - (w0 + w1 + w2 + w3) = 0 := by omega
    have h2 : (w2 + w3) - (w0 + w1 + w2 + w3) = 0 := by omega
    have h3 : w3 - (w0 + w1 + w2 + w3) = 0 := by omega
    rw [h0, mul_zero, ite_self, h1, mul_zero, ite_self, h2, mul_zero, ite_self, h3, mul_zero, ite_self] at h
    omega
  have hL1_nat : r1 + r2 + r3 ≤ w1 + w2 + w3 := by
    have h := hwide 1 r0 (w1 + w2 + w3)
    rw [hcol0, hT_block r0 (w1 + w2 + w3) (Or.inr (Or.inl rfl))] at h
    have hna : ¬ r0 ≤ 0 := by omega
    have h1 : (w1 + w2 + w3) - (w1 + w2 + w3) = 0 := by omega
    have h2 : (w2 + w3) - (w1 + w2 + w3) = 0 := by omega
    have h3 : w3 - (w1 + w2 + w3) = 0 := by omega
    rw [if_neg hna, h1, mul_zero, ite_self, h2, mul_zero, ite_self, h3, mul_zero, ite_self] at h
    omega
  have hL2_nat : r2 + r3 ≤ w2 + w3 := by
    have h := hwide 1 (r0 + r1) (w2 + w3)
    rw [hcol0, hT_block (r0 + r1) (w2 + w3) (Or.inr (Or.inr (Or.inl rfl)))] at h
    have hna0 : ¬ r0 + r1 ≤ 0 := by omega
    have hna1 : ¬ r0 + r1 ≤ r0 := by omega
    have h2 : (w2 + w3) - (w2 + w3) = 0 := by omega
    have h3 : w3 - (w2 + w3) = 0 := by omega
    rw [if_neg hna0, if_neg hna1, h2, mul_zero, ite_self, h3, mul_zero, ite_self] at h
    omega
  have hL3_nat : r3 ≤ w3 := by
    have h := hwide 1 (r0 + r1 + r2) w3
    rw [hcol0, hT_block (r0 + r1 + r2) w3 (Or.inr (Or.inr (Or.inr rfl)))] at h
    have hna0 : ¬ r0 + r1 + r2 ≤ 0 := by omega
    have hna1 : ¬ r0 + r1 + r2 ≤ r0 := by omega
    have hna2 : ¬ r0 + r1 + r2 ≤ r0 + r1 := by omega
    have h3 : w3 - w3 = 0 := by omega
    rw [if_neg hna0, if_neg hna1, if_neg hna2, h3, mul_zero, ite_self] at h
    omega
  let r0z : ℤ := r0; let r1z : ℤ := r1; let r2z : ℤ := r2; let r3z : ℤ := r3
  let w0z : ℤ := w0; let w1z : ℤ := w1; let w2z : ℤ := w2; let w3z : ℤ := w3
  have hr0z : 0 < r0z := by omega
  have hr1z : 0 < r1z := by omega
  have hr2z : 0 < r2z := by omega
  have hr3z : 0 < r3z := by omega
  have hw0z : 0 < w0z := by omega
  have hw1z : 0 < w1z := by omega
  have hw2z : 0 < w2z := by omega
  have hw3z : 0 < w3z := by omega
  have hL0z : 0 ≤ w0z + w1z + w2z + w3z - r0z - r1z - r2z - r3z := by omega
  have hL1z : 0 ≤ w1z + w2z + w3z - r1z - r2z - r3z := by omega
  have hL2z : 0 ≤ w2z + w3z - r2z - r3z := by omega
  have hL3z : 0 ≤ w3z - r3z := by omega
  obtain ⟨hW002z, hW101z, hW102z, hW103z, hW111z, hW112z, hW113z, hW122z, hW123z, hW202z⟩ :=
    wide4_hW_cuts_1 μ r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hwide hS3 hS2 hS1 hS0 hT_block
  obtain ⟨hW203z, hW212z, hW213z, hW222z, hW223z, hW233z, hW303z, hW313z, hW323z, hW333z⟩ :=
    wide4_hW_cuts_2 μ r0 r1 r2 r3 w0 w1 w2 w3 hr0 hr1 hr2 hr3 hwide hS3 hS2 hS1 hS0 hT_block
  obtain ⟨hC1z, hC2z, hC12z, hC13z, _, _, _⟩ :=
    wide4_extra_cuts r0z r1z r2z r3z w0z w1z w2z w3z hr0z hr1z hr2z hr3z hw0z hw1z hw2z hw3z
      hL2z hW101z hW102z hW103z hW202z hW212z
  obtain ⟨a, b, z, ha_lo, ha_hi, hb_lo, hb_hi, hz_lo, hz_hi, h1_lo, h1_hi, h2_lo, h2_hi, h3_lo, h3_hi⟩ :=
    wide4_abz_exists r0z r1z r2z r3z w0z w1z w2z w3z hr0z hr1z hr2z hr3z hw0z hw1z hw2z hw3z hL0z hL1z hL2z hL3z hW002z hW101z hW102z hW103z hW111z hW112z hW113z hW122z hW123z hW202z hW203z hW212z hW213z hW222z hW223z hW233z hW303z hW313z hW323z hW333z
  have ha0 : 0 ≤ a := le_trans (le_max_left _ _) ha_lo
  have ha_w12 : a ≤ w1z * w2z := le_trans ha_hi (min_le_left _ _)
  have ha_r12 : a ≤ r1z * w2z := le_trans ha_hi (min_le_right _ _)
  have ha_223 : r0z * (2 * w2z + w3z - (w0z + w1z + w2z + w3z)) + (r1z + r2z) * w2z - w2z * (w2z + w3z) ≤ a :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha_lo
  have ha_113 : r0z * (2 * w1z + w3z - (w0z + w1z + w2z + w3z)) + r1z * w1z - w1z * (w1z + w3z) ≤ a :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_lo
  have hb0 : 0 ≤ b := le_trans (le_max_left _ _) hb_lo
  have hb_w13 : b ≤ w1z * w3z := le_trans hb_hi (min_le_left _ _)
  have hb_r13 : b ≤ r1z * w3z := le_trans hb_hi (min_le_right _ _)
  have hb_323 : r0z * (w2z + 2 * w3z - (w0z + w1z + w2z + w3z)) + (r1z + r2z + r3z) * w3z - w3z * (w2z + w3z) ≤ b :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb_lo
  have hb_112 : r0z * (2 * w1z + w2z - (w0z + w1z + w2z + w3z)) + r1z * w1z - w1z * (w1z + w2z) ≤ b :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb_lo
  have hz0 : 0 ≤ z := le_trans (le_max_left _ _) hz_lo
  have hz_313 : r0z * (w1z + 2 * w3z - (w0z + w1z + w2z + w3z)) + (r1z + r2z + r3z) * w3z - w3z * (w1z + w3z) ≤ z :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hz_lo
  have hz_212 : r0z * (w1z + 2 * w2z - (w0z + w1z + w2z + w3z)) + (r1z + r2z) * w2z - w2z * (w1z + w2z) ≤ z :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hz_lo
  have h1_11 : r1z * w1z - w1z * w1z ≤ a + b := le_trans (le_max_left _ _) h1_lo
  have h1_c1 : r0z * (2 * w1z - (w0z + w1z + w2z + w3z)) + r1z * w1z - w1z * w1z ≤ a + b :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1_lo
  have h1_c23 : r0z * (2 * (w2z + w3z) - (w0z + w1z + w2z + w3z)) + (r1z + r2z) * w2z + (r1z + r2z + r3z) * w3z - (w2z + w3z) * (w2z + w3z) ≤ a + b :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1_lo
  have h2_22 : (r1z + r2z) * w2z - w2z * w2z ≤ a + z := le_trans (le_max_left _ _) h2_lo
  have h2_c2 : r0z * (2 * w2z - (w0z + w1z + w2z + w3z)) + (r1z + r2z) * w2z - w2z * w2z ≤ a + z :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h2_lo
  have h2_c13 : r0z * (2 * (w1z + w3z) - (w0z + w1z + w2z + w3z)) + r1z * w1z + (r1z + r2z + r3z) * w3z - (w1z + w3z) * (w1z + w3z) ≤ a + z :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h2_lo
  have h3_33 : (r1z + r2z + r3z) * w3z - w3z * w3z ≤ b + z := le_trans (le_max_left _ _) h3_lo
  have h3_c3 : r0z * (2 * w3z - (w0z + w1z + w2z + w3z)) + (r1z + r2z + r3z) * w3z - w3z * w3z ≤ b + z :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h3_lo
  have h3_c12 : r0z * (2 * (w1z + w2z) - (w0z + w1z + w2z + w3z)) + r1z * w1z + (r1z + r2z) * w2z - (w1z + w2z) * (w1z + w2z) ≤ b + z :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h3_lo
  let Ux2 : ℤ := min (w2z * w3z) (min (r2z * w2z) (r2z * w3z))
  let x2 : ℤ := min Ux2 z
  let c : ℤ := z - x2
  have hUx2_nn : 0 ≤ Ux2 :=
    le_min (mul_nonneg (le_of_lt hw2z) (le_of_lt hw3z))
      (le_min (mul_nonneg (le_of_lt hr2z) (le_of_lt hw2z)) (mul_nonneg (le_of_lt hr2z) (le_of_lt hw3z)))
  have hx2_nn : 0 ≤ x2 := le_min hUx2_nn hz0
  have hx2_le_r2w2 : x2 ≤ r2z * w2z := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hx2_le_r2w3 : x2 ≤ r2z * w3z := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hc_nn : 0 ≤ c := by dsimp only [c, x2]; omega
  have h11_nn : 0 ≤ r1z * w1z - a - b := by omega
  have h22_nn : 0 ≤ r1z * w2z - a - c := by
    dsimp only [c, x2]
    rcases min_choice Ux2 z with h | h
    · rw [h]; dsimp only [Ux2] at h2_hi ⊢; omega
    · rw [h]; omega
  have h33_nn : 0 ≤ r1z * w3z - b - c := by
    dsimp only [c, x2]
    rcases min_choice Ux2 z with h | h
    · rw [h]; dsimp only [Ux2] at h3_hi ⊢; omega
    · rw [h]; omega
  let wVec : Fin 4 → ℤ := ![w0z, w1z, w2z, w3z]
  let C0z : Fin 4 → Fin 4 → ℤ := fun j l =>
    match j.val, l.val with
    | 0, _ => w0z * wVec l
    | _, 0 => wVec j * w0z
    | 1, 1 => w1z * w1z - r1z * w1z + a + b
    | 1, 2 => w1z * w2z - a
    | 2, 1 => w1z * w2z - a
    | 1, 3 => w1z * w3z - b
    | 3, 1 => w1z * w3z - b
    | 2, 2 => w2z * w2z - (r1z + r2z) * w2z + a + z
    | 2, 3 => w2z * w3z - z
    | 3, 2 => w2z * w3z - z
    | 3, 3 => w3z * w3z - (r1z + r2z + r3z) * w3z + b + z
    | _, _ => 0
  have hC0_nn : ∀ j l : Fin 4, 0 ≤ C0z j l := by
    intro j l
    fin_cases j <;> fin_cases l <;> dsimp only [C0z, wVec] <;> simp <;>
      first | exact mul_nonneg (le_of_lt hw0z) (le_of_lt hw0z)
            | exact mul_nonneg (le_of_lt hw0z) (le_of_lt hw1z)
            | exact mul_nonneg (le_of_lt hw0z) (le_of_lt hw2z)
            | exact mul_nonneg (le_of_lt hw0z) (le_of_lt hw3z)
            | exact mul_nonneg (le_of_lt hw1z) (le_of_lt hw0z)
            | exact mul_nonneg (le_of_lt hw2z) (le_of_lt hw0z)
            | exact mul_nonneg (le_of_lt hw3z) (le_of_lt hw0z)
            | linarith only [h1_11, ha_w12, hb_w13, h2_22, hz_hi, h3_33]
  have hC0_le : ∀ j l : Fin 4, C0z j l ≤ wVec j * wVec l := by
    have hr3w3 : 0 ≤ r3z * w3z := mul_nonneg (le_of_lt hr3z) (le_of_lt hw3z)
    have h22_z : 0 ≤ r1z * w2z - a - (z - x2) := h22_nn
    have h33_z : 0 ≤ r1z * w3z - b - (z - x2) := h33_nn
    intro j l
    fin_cases j <;> fin_cases l <;> dsimp only [C0z, wVec] <;> simp <;>
      linarith only [ha0, hb0, hz0, h11_nn, h22_z, h33_z, hx2_le_r2w2, hx2_le_r2w3, hr3w3]
  have hC0_row : ∀ j : Fin 4, r0z * wVec j ≤ ∑ l : Fin 4, C0z j l := by
    intro j
    rw [Fin.sum_univ_four]
    fin_cases j <;> dsimp only [C0z, wVec] <;> simp
    · have hp : 0 ≤ w0z * (w0z + w1z + w2z + w3z - r0z) := mul_nonneg (le_of_lt hw0z) (by omega); linarith only [hp]
    · have hp : 0 ≤ w1z * (w0z + w1z + w2z + w3z - r0z - r1z) := mul_nonneg (le_of_lt hw1z) (by omega); linarith only [hp]
    · have hp : 0 ≤ w2z * (w0z + w1z + w2z + w3z - r0z - r1z - r2z) := mul_nonneg (le_of_lt hw2z) (by omega); linarith only [hp]
    · have hp : 0 ≤ w3z * (w0z + w1z + w2z + w3z - r0z - r1z - r2z - r3z) := mul_nonneg (le_of_lt hw3z) (by omega); linarith only [hp]
  have hC0_col : ∀ l : Fin 4, r0z * wVec l ≤ ∑ j : Fin 4, C0z j l := by
    intro l
    have hsym : ∀ j : Fin 4, C0z j l = C0z l j := by
      intro j; fin_cases j <;> fin_cases l <;> dsimp only [C0z, wVec] <;> simp <;> ring
    have heq : ∑ j : Fin 4, C0z j l = ∑ j : Fin 4, C0z l j := Finset.sum_congr rfl fun j _ => hsym j
    rw [heq]; exact hC0_row l
  have h0free : ∀ (J L : Finset (Fin 4)), (0 : Fin 4) ∉ J → (0 : Fin 4) ∉ L →
      0 ≤ r0z * ((∑ k : Fin 4, wVec k) - (∑ j ∈ J, wVec j) - (∑ l ∈ L, wVec l)) +
        ∑ j ∈ J, ∑ l ∈ L, C0z j l := by
    intro J L hJ0 hL0
    have hsumW : ∑ k : Fin 4, wVec k = w0z + w1z + w2z + w3z := by
      rw [Fin.sum_univ_four]; dsimp only [wVec]; simp [add_assoc]
    have hsumS : ∀ (S : Finset (Fin 4)), (0 : Fin 4) ∉ S →
        ∑ j ∈ S, wVec j = (if decide ((1 : Fin 4) ∈ S) then w1z else 0) +
          (if decide ((2 : Fin 4) ∈ S) then w2z else 0) +
          (if decide ((3 : Fin 4) ∈ S) then w3z else 0) := by
      intro S hS0
      have h1 : S = Finset.univ.filter (· ∈ S) := by ext x; simp
      rw [h1, Finset.sum_filter, Fin.sum_univ_four]
      simp [hS0, wVec, add_assoc]
    have hsumC : ∑ j ∈ J, ∑ l ∈ L, C0z j l =
        (if decide ((1 : Fin 4) ∈ J) then
            (if decide ((1 : Fin 4) ∈ L) then w1z * w1z - r1z * w1z + a + b else 0) +
            (if decide ((2 : Fin 4) ∈ L) then w1z * w2z - a else 0) +
            (if decide ((3 : Fin 4) ∈ L) then w1z * w3z - b else 0) else 0) +
        (if decide ((2 : Fin 4) ∈ J) then
            (if decide ((1 : Fin 4) ∈ L) then w1z * w2z - a else 0) +
            (if decide ((2 : Fin 4) ∈ L) then w2z * w2z - (r1z + r2z) * w2z + a + z else 0) +
            (if decide ((3 : Fin 4) ∈ L) then w2z * w3z - z else 0) else 0) +
        (if decide ((3 : Fin 4) ∈ J) then
            (if decide ((1 : Fin 4) ∈ L) then w1z * w3z - b else 0) +
            (if decide ((2 : Fin 4) ∈ L) then w2z * w3z - z else 0) +
            (if decide ((3 : Fin 4) ∈ L) then w3z * w3z - (r1z + r2z + r3z) * w3z + b + z else 0) else 0) := by
      have h1 : J = Finset.univ.filter (· ∈ J) := by ext x; simp
      conv_lhs => rw [h1, Finset.sum_filter, Fin.sum_univ_four]
      simp only [hJ0, ↓reduceIte, zero_add]
      have hrowL (j : Fin 4) : ∑ l ∈ L, C0z j l =
          (if decide ((1 : Fin 4) ∈ L) then C0z j 1 else 0) +
          (if decide ((2 : Fin 4) ∈ L) then C0z j 2 else 0) +
          (if decide ((3 : Fin 4) ∈ L) then C0z j 3 else 0) := by
        have h2 : L = Finset.univ.filter (· ∈ L) := by ext x; simp
        conv_lhs => rw [h2, Finset.sum_filter, Fin.sum_univ_four]
        simp [hL0]
      rw [hrowL 1, hrowL 2, hrowL 3]
      simp only [decide_eq_true_eq]
      dsimp only [C0z]
      congr!
    rw [hsumW, hsumS J hJ0, hsumS L hL0, hsumC]
    have hres := layer0_0free_fin4_bool r0z r1z r2z r3z w0z w1z w2z w3z a b z
      hr0z hw0z hw1z hw2z hw3z
      (sub_nonneg.mpr ha_223) (sub_nonneg.mpr ha_113) (sub_nonneg.mpr hb_323) (sub_nonneg.mpr hb_112)
      (sub_nonneg.mpr hz_313) (sub_nonneg.mpr hz_212) (sub_nonneg.mpr h1_c1) (sub_nonneg.mpr h1_c23)
      (sub_nonneg.mpr h2_c2) (sub_nonneg.mpr h2_c13) (sub_nonneg.mpr h3_c3) (sub_nonneg.mpr h3_c12)
      (sub_nonneg.mpr ha_w12) (sub_nonneg.mpr hb_w13) (sub_nonneg.mpr hz_hi)
      hW101z hW102z hW103z hC1z hC2z hC12z hC13z
      (decide ((1 : Fin 4) ∈ J)) (decide ((2 : Fin 4) ∈ J)) (decide ((3 : Fin 4) ∈ J))
      (decide ((1 : Fin 4) ∈ L)) (decide ((2 : Fin 4) ∈ L)) (decide ((3 : Fin 4) ∈ L))
    linarith only [hres]
  have hall_cuts := layer0_zero_elim (by omega : 0 < 4) r0z wVec C0z
    (fun j => by fin_cases j <;> dsimp only [wVec] <;> simp <;> omega)
    hC0_le
    (fun l => by fin_cases l <;> dsimp only [C0z, wVec] <;> simp)
    (fun j => by fin_cases j <;> dsimp only [C0z, wVec] <;> simp)
    hC0_row hC0_col h0free
  let wNat : Fin 4 → ℕ := ![w0, w1, w2, w3]
  let a0 : Fin 4 → ℕ := fun j => r0 * wNat j
  let C0Nat : Fin 4 → Fin 4 → ℕ := fun j l => (C0z j l).toNat
  have hC0Nat_cast : ∀ j l : Fin 4, (C0Nat j l : ℤ) = C0z j l := fun j l =>
    Int.toNat_of_nonneg (hC0_nn j l)
  have hwVec_cast : ∀ j : Fin 4, (wNat j : ℤ) = wVec j := fun j => by
    fin_cases j <;> rfl
  have hcut_nat : ∀ (I J : Finset (Fin 4)),
      ∑ i ∈ I, a0 i + ∑ j ∈ J, a0 j ≤ ∑ i : Fin 4, a0 i + ∑ i ∈ I, ∑ j ∈ J, C0Nat i j := by
    intro I J
    have hz := hall_cuts I J
    have hcast : ((∑ i ∈ I, a0 i + ∑ j ∈ J, a0 j : ℕ) : ℤ) ≤
        ((∑ i : Fin 4, a0 i + ∑ i ∈ I, ∑ j ∈ J, C0Nat i j : ℕ) : ℤ) := by
      push_cast
      simp only [a0, Nat.cast_mul, hwVec_cast, hC0Nat_cast]
      have h1 : ∑ i ∈ I, (r0 : ℤ) * wVec i = r0z * ∑ i ∈ I, wVec i := by rw [← Finset.mul_sum]
      have h2 : ∑ j ∈ J, (r0 : ℤ) * wVec j = r0z * ∑ j ∈ J, wVec j := by rw [← Finset.mul_sum]
      have h3 : ∑ i : Fin 4, (r0 : ℤ) * wVec i = r0z * ∑ i : Fin 4, wVec i := by rw [← Finset.mul_sum]
      linarith only [hz, h1, h2, h3]
    exact Int.ofNat_le.mp hcast
  obtain ⟨X0, hX0_le, hX0_row, hX0_col⟩ := exists_matrix_of_cut_cond a0 a0 C0Nat rfl hcut_nat
  exact wide4_assemble_coloring μ r0 r1 r2 r3 w0 w1 w2 w3 hL0_nat hμ a b z x2
    ha0 hb0 hx2_nn hc_nn h11_nn h22_nn h33_nn hx2_le_r2w2 hx2_le_r2w3 X0
    (fun j l => by have h := Int.ofNat_le.mpr (hX0_le j l); rw [hC0Nat_cast j l] at h; exact h)
    hX0_row hX0_col

private theorem exists_4step_params (μ : YoungDiagram)
    (h4 : ∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁)
    (hno5 : ¬ ∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) :
    ∃ r0 r1 r2 r3 w0 w1 w2 w3 : ℕ,
      1 ≤ r0 ∧ 1 ≤ r1 ∧ 1 ≤ r2 ∧ 1 ≤ r3 ∧ 1 ≤ w0 ∧ 1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ w3 ∧
      ∀ p : ℕ × ℕ, p ∈ μ ↔
        (p.1 < r0 ∧ p.2 < w0 + w1 + w2 + w3) ∨
        (r0 ≤ p.1 ∧ p.1 < r0 + r1 ∧ p.2 < w1 + w2 + w3) ∨
        (r0 + r1 ≤ p.1 ∧ p.1 < r0 + r1 + r2 ∧ p.2 < w2 + w3) ∨
        (r0 + r1 + r2 ≤ p.1 ∧ p.1 < r0 + r1 + r2 + r3 ∧ p.2 < w3) := by
  classical
  obtain ⟨j1, j2, j3, j4, hj4_pos, hj43, hj32, hj21⟩ := h4
  let R : ℕ := μ.colLen 0
  let c0 : ℕ := μ.rowLen 0
  have hj2_R : j2 < R := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hj3_R : j3 < R := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have hj4_R : j4 < R := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj4_pos)
  have hj1_c0 : μ.rowLen j1 ≤ c0 := μ.rowLen_anti 0 j1 (Nat.zero_le _)
  have hex1 : ∃ i : ℕ, i < R ∧ μ.rowLen i < c0 := ⟨j2, hj2_R, by omega⟩
  let r0 : ℕ := Nat.find hex1
  have hr0_spec : r0 < R ∧ μ.rowLen r0 < c0 := Nat.find_spec hex1
  have hr0_pos : 1 ≤ r0 := by
    by_contra h0; have hr0_eq : r0 = 0 := by omega
    have := hr0_spec.2; rw [hr0_eq] at this; exact lt_irrefl c0 this
  let c1 : ℕ := μ.rowLen r0
  have hc1_lt : c1 < c0 := hr0_spec.2
  have hc1_ge_j2 : μ.rowLen j2 ≤ c1 := by
    by_cases hle : r0 ≤ j2
    · exact μ.rowLen_anti r0 j2 hle
    · exfalso; exact Nat.find_min hex1 (by omega : j2 < r0) ⟨hj2_R, by omega⟩
  have hex2 : ∃ i : ℕ, i < R ∧ μ.rowLen i < c1 := ⟨j3, hj3_R, by omega⟩
  let r01 : ℕ := Nat.find hex2
  have hr01_spec : r01 < R ∧ μ.rowLen r01 < c1 := Nat.find_spec hex2
  have hr0_lt_r01 : r0 < r01 := by
    by_contra hle; have := μ.rowLen_anti r01 r0 (by omega)
    have := hr01_spec.2; dsimp only [c1] at this; omega
  let c2 : ℕ := μ.rowLen r01
  have hc2_lt : c2 < c1 := hr01_spec.2
  have hc2_ge_j3 : μ.rowLen j3 ≤ c2 := by
    by_cases hle : r01 ≤ j3
    · exact μ.rowLen_anti r01 j3 hle
    · exfalso; exact Nat.find_min hex2 (by omega : j3 < r01) ⟨hj3_R, by omega⟩
  have hex3 : ∃ i : ℕ, i < R ∧ μ.rowLen i < c2 := ⟨j4, hj4_R, by omega⟩
  let r012 : ℕ := Nat.find hex3
  have hr012_spec : r012 < R ∧ μ.rowLen r012 < c2 := Nat.find_spec hex3
  have hr01_lt_r012 : r01 < r012 := by
    by_contra hle; have := μ.rowLen_anti r012 r01 (by omega)
    have := hr012_spec.2; dsimp only [c2] at this; omega
  let c3 : ℕ := μ.rowLen r012
  have hc3_lt : c3 < c2 := hr012_spec.2
  have hc3_pos : 1 ≤ c3 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr012_spec.1)
  have hno_below_c3 : ∀ i : ℕ, i < R → c3 ≤ μ.rowLen i := by
    intro i hi; by_contra hlt; apply hno5
    have hipos : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    exact ⟨0, r0, r01, r012, i, hipos, by omega, hc3_lt, hc2_lt, hc1_lt⟩
  refine ⟨r0, r01 - r0, r012 - r01, R - r012, c0 - c1, c1 - c2, c2 - c3, c3,
    hr0_pos, by omega, by omega, by omega, by omega, by omega, by omega, hc3_pos, fun p => ?_⟩
  have h12 : r0 + (r01 - r0) = r01 := by omega
  have h123 : r01 + (r012 - r01) = r012 := by omega
  have h1234 : r012 + (R - r012) = R := by omega
  have hw23 : (c2 - c3) + c3 = c2 := by omega
  have hw123 : (c1 - c2) + (c2 - c3) + c3 = c1 := by omega
  have hw0123 : (c0 - c1) + (c1 - c2) + (c2 - c3) + c3 = c0 := by omega
  rw [h12, h123, h1234, hw23, hw123, hw0123]
  constructor
  · intro hp
    have hpR : p.1 < R := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
    have hplen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
    by_cases h1 : p.1 < r0
    · exact Or.inl ⟨h1, lt_of_lt_of_le hplen (μ.rowLen_anti 0 p.1 (Nat.zero_le _))⟩
    · by_cases h2 : p.1 < r01
      · exact Or.inr (Or.inl ⟨by omega, h2, lt_of_lt_of_le hplen (μ.rowLen_anti r0 p.1 (by omega))⟩)
      · by_cases h3 : p.1 < r012
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, lt_of_lt_of_le hplen (μ.rowLen_anti r01 p.1 (by omega))⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, hpR, lt_of_lt_of_le hplen (μ.rowLen_anti r012 p.1 (by omega))⟩))
  · rintro (⟨h1, hj⟩ | ⟨_, h2, hj⟩ | ⟨_, h3, hj⟩ | ⟨_, hpR, hj⟩)
    · have hnot := Nat.find_min hex1 h1
      have hge : c0 ≤ μ.rowLen p.1 := by by_contra hlt; exact hnot ⟨by omega, by omega⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · have hnot := Nat.find_min hex2 h2
      have hge : c1 ≤ μ.rowLen p.1 := by by_contra hlt; exact hnot ⟨by omega, by omega⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · have hnot := Nat.find_min hex3 h3
      have hge : c2 ≤ μ.rowLen p.1 := by by_contra hlt; exact hnot ⟨by omega, by omega⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · have hge := hno_below_c3 p.1 hpR
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)

theorem cdsColorable_of_wide_4step (μ : YoungDiagram)
    (h4 : ∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁)
    (hno5 : ¬ ∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁)
    (hwide : ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
      k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) :
    μ.toSimpleGraph.CDSColorable := by
  obtain ⟨r0, r1, r2, r3, w0, w1, w2, w3, hr0, hr1, hr2, hr3, hw0, hw1, hw2, hw3, hμ⟩ :=
    exists_4step_params μ h4 hno5
  exact cdsColorable_of_wide_4step_params μ r0 r1 r2 r3 w0 w1 w2 w3
    hr0 hr1 hr2 hr3 hw0 hw1 hw2 hw3 hμ hwide

/- ### 6. Hypotheses and main reduction of R1.H2.R2.H2 -/

private theorem transpose_4step_params (μ : YoungDiagram)
    (h4 : ∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁)
    (hno5 : ¬ ∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) :
    ∃ r0 r1 r2 r3 w0 w1 w2 w3 : ℕ,
      1 ≤ r0 ∧ 1 ≤ r1 ∧ 1 ≤ r2 ∧ 1 ≤ r3 ∧ 1 ≤ w0 ∧ 1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ w3 ∧
      ∀ p : ℕ × ℕ, p ∈ μ.transpose ↔
        (p.1 < r0 ∧ p.2 < w0 + w1 + w2 + w3) ∨
        (r0 ≤ p.1 ∧ p.1 < r0 + r1 ∧ p.2 < w1 + w2 + w3) ∨
        (r0 + r1 ≤ p.1 ∧ p.1 < r0 + r1 + r2 ∧ p.2 < w2 + w3) ∨
        (r0 + r1 + r2 ≤ p.1 ∧ p.1 < r0 + r1 + r2 + r3 ∧ p.2 < w3) := by
  obtain ⟨r0, r1, r2, r3, w0, w1, w2, w3, hr0, hr1, hr2, hr3, hw0, hw1, hw2, hw3, hμ⟩ :=
    exists_4step_params μ h4 hno5
  refine ⟨w3, w2, w1, w0, r3, r2, r1, r0, hw3, hw2, hw1, hw0, hr3, hr2, hr1, hr0, fun p => ?_⟩
  rw [YoungDiagram.mem_transpose, hμ p.swap]
  dsimp only [Prod.swap]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · by_cases p1 : p.1 < w3
      · exact Or.inl ⟨p1, by omega⟩
      · by_cases p2 : p.1 < w3 + w2
        · exact Or.inr (Or.inl ⟨by omega, p2, by omega⟩)
        · by_cases p3 : p.1 < w3 + w2 + w1
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, p3, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h1⟩))
    · by_cases p1 : p.1 < w3
      · exact Or.inl ⟨p1, by omega⟩
      · by_cases p2 : p.1 < w3 + w2
        · exact Or.inr (Or.inl ⟨by omega, p2, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · by_cases p1 : p.1 < w3
      · exact Or.inl ⟨p1, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inl ⟨h3, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · by_cases q1 : p.2 < r0
      · exact Or.inl ⟨q1, by omega⟩
      · by_cases q2 : p.2 < r0 + r1
        · exact Or.inr (Or.inl ⟨by omega, q2, by omega⟩)
        · by_cases q3 : p.2 < r0 + r1 + r2
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, q3, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, h1⟩))
    · by_cases q1 : p.2 < r0
      · exact Or.inl ⟨q1, by omega⟩
      · by_cases q2 : p.2 < r0 + r1
        · exact Or.inr (Or.inl ⟨by omega, q2, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · by_cases q1 : p.2 < r0
      · exact Or.inl ⟨q1, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inl ⟨h3, by omega⟩

def H1 : Prop :=
  ∀ (μ : YoungDiagram),
    (∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
      k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) →
    (¬ ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.transpose.colLen j ≤
      k * (a + b) + {x : μ.transpose.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard) →
    μ.toSimpleGraph.CDSColorable

def H2 : Prop :=
  ∀ (μ : YoungDiagram),
    (∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∀ i : ℕ, i < μ.colLen 0 → μ.colLen 0 ≤ μ.rowLen i) →
    (¬ ∀ j : ℕ, j < μ.rowLen 0 → μ.rowLen 0 ≤ μ.colLen j) →
    μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2.H2 := by
  classical
  intro hH1 hH2 μ h4
  by_cases h5 : ∃ i₁ i₂ i₃ i₄ i₅ : ℕ, 0 < μ.rowLen i₅ ∧ μ.rowLen i₅ < μ.rowLen i₄ ∧
      μ.rowLen i₄ < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁
  · by_cases hsq1 : ∀ i : ℕ, i < μ.colLen 0 → μ.colLen 0 ≤ μ.rowLen i
    · exact cdsColorable_of_minRowLen_ge_colLen μ hsq1
    · by_cases hsq2 : ∀ j : ℕ, j < μ.rowLen 0 → μ.rowLen 0 ≤ μ.colLen j
      · apply cdsColorable_of_transpose μ
        refine cdsColorable_of_minRowLen_ge_colLen μ.transpose fun j hj => ?_
        rw [YoungDiagram.colLen_transpose] at hj ⊢
        rw [YoungDiagram.rowLen_transpose]
        exact hsq2 j hj
      · exact hH2 μ h5 hsq1 hsq2
  · by_cases hw1 : ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.colLen j ≤
        k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard
    · exact cdsColorable_of_wide_4step μ h4 h5 hw1
    · by_cases hw2 : ∀ k a b : ℕ, ∑ j ∈ Finset.range k, μ.transpose.colLen j ≤
          k * (a + b) + {x : μ.transpose.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard
      · apply cdsColorable_of_transpose μ
        obtain ⟨r0, r1, r2, r3, w0, w1, w2, w3, hr0, hr1, hr2, hr3, hw0, hw1, hw2', hw3, hμT⟩ :=
          transpose_4step_params μ h4 h5
        exact cdsColorable_of_wide_4step_params μ.transpose r0 r1 r2 r3 w0 w1 w2 w3
          hr0 hr1 hr2 hr3 hw0 hw1 hw2' hw3 hμT hw2
      · exact hH1 μ h4 h5 hw1 hw2

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2_H2_R2
