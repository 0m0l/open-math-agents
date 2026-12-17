import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @deetilya

/-! Normalize the five shared-triple seven-pair layouts across heavy, exterior, one-secant, and triple-secant lines, then split by pattern. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators

private abbrev Columns (n : Nat) := Fin n → Finset (Fin 6)

private def shared {n : Nat} (C : Columns n) : Finset (Fin n) :=
  univ.filter fun p => 2 ≤ (C p).card

private def layoutOf {n : Nat} (C : Columns n) : Finset (Finset (Fin 6)) :=
  (shared C).image C

private def fiber {n : Nat} (C : Columns n) (s : Finset (Fin 6)) : Finset (Fin n) :=
  univ.filter fun p => C p = s

private lemma mem_fiber {n : Nat} (C : Columns n) (s : Finset (Fin 6)) (p : Fin n) :
    p ∈ fiber C s ↔ C p = s := by simp [fiber]

private lemma injective_shared {n : Nat} (C : Columns n)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1) :
    (shared C : Set (Fin n)).InjOn C := by
  intro p hp q hq same
  by_contra different
  have small := overlap p q different
  rw [same, Finset.inter_self] at small
  have many := (mem_filter.mp (mem_coe.mp hq)).2
  omega

private lemma high_fiber {n : Nat} (C : Columns n)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (s : Finset (Fin 6)) (many : 2 ≤ s.card) :
    (fiber C s).card = if s ∈ layoutOf C then 1 else 0 := by
  by_cases yes : s ∈ layoutOf C
  · rw [if_pos yes]
    obtain ⟨p, hp, eq⟩ := mem_image.mp yes
    apply card_eq_one.mpr
    refine ⟨p, ?_⟩
    ext q
    rw [mem_fiber, mem_singleton]
    constructor
    · intro hs
      have hq : q ∈ shared C := mem_filter.mpr ⟨mem_univ _, hs.symm ▸ many⟩
      exact injective_shared C overlap hq hp (hs.trans eq.symm)
    · rintro rfl
      exact eq
  · rw [if_neg yes]
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    have hs := (mem_fiber C s p).mp hp
    have here : p ∈ shared C := mem_filter.mpr ⟨mem_univ _, hs.symm ▸ many⟩
    exact yes (hs ▸ mem_image_of_mem C here)

private lemma single_fiber {n : Nat} (C : Columns n)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (a : Fin 6) :
    (fiber C {a}).card + ((layoutOf C).filter fun s => a ∈ s).card =
      (univ.filter fun p => a ∈ C p).card := by
  let high := (shared C).filter fun p => a ∈ C p
  have image_high : high.image C = (layoutOf C).filter fun s => a ∈ s := by
    ext s
    constructor
    · rintro hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
      obtain ⟨sharedp, one⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image_of_mem _ sharedp, one⟩
    · rintro hs
      obtain ⟨in_layout, one⟩ := mem_filter.mp hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp in_layout
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, one⟩, rfl⟩
  have inj : (high : Set (Fin n)).InjOn C := fun p hp q hq same =>
    injective_shared C overlap (filter_subset _ _ hp) (filter_subset _ _ hq) same
  have high_count := card_image_of_injOn inj
  rw [image_high] at high_count
  have apart : Disjoint (fiber C {a}) high := by
    rw [disjoint_left]
    intro p hf hp
    have hs := (mem_fiber C {a} p).mp hf
    have many := (mem_filter.mp ((mem_filter.mp hp).1)).2
    rw [hs, card_singleton] at many
    omega
  have cover : fiber C {a} ∪ high = univ.filter fun p => a ∈ C p := by
    ext p
    rw [mem_union, mem_fiber]
    have hit : p ∈ (univ.filter fun p => a ∈ C p) ↔ a ∈ C p := by simp
    rw [hit]
    constructor
    · rintro (one | above)
      · rw [one]; simp
      · exact (mem_filter.mp above).2
    · intro on_a
      by_cases many : 2 ≤ (C p).card
      · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ p, many⟩, on_a⟩)
      · apply Or.inl
        symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr on_a)
        rw [card_singleton]
        omega
  rw [high_count, ← card_union_of_disjoint apart, cover]

private lemma sum_fibers {n : Nat} (C : Columns n) :
    (∑ s : Finset (Fin 6), (fiber C s).card) = n := by
  calc
    _ = ∑ s : Finset (Fin 6), ∑ p : Fin n, if C p = s then (1 : Nat) else 0 := by
      apply sum_congr rfl
      intro s _
      rw [← sum_filter]
      simp [fiber]
    _ = ∑ p : Fin n, ∑ s : Finset (Fin 6), if C p = s then (1 : Nat) else 0 := sum_comm
    _ = n := by simp [eq_comm]

private theorem relabel_columns {n k : Nat} (C D : Columns n)
    (c_overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (d_overlap : ∀ p q, p ≠ q → (D p ∩ D q).card ≤ 1)
    (c_row : ∀ a, (univ.filter fun p => a ∈ C p).card = k)
    (d_row : ∀ a, (univ.filter fun p => a ∈ D p).card = k)
    (same : layoutOf C = layoutOf D) :
    ∃ e : Equiv.Perm (Fin n), ∀ p, D (e p) = C p := by
  classical
  have counts_ne (s : Finset (Fin 6)) (nonzero : s ≠ ∅) : (fiber C s).card = (fiber D s).card := by
    by_cases large : 2 ≤ s.card
    · rw [high_fiber C c_overlap s large, high_fiber D d_overlap s large, same]
    · have pos : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr nonzero)
      obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : s.card = 1)
      have left := single_fiber C c_overlap a
      have right := single_fiber D d_overlap a
      rw [same, c_row] at left
      rw [d_row] at right
      omega
  have all_counts (s : Finset (Fin 6)) : (fiber C s).card = (fiber D s).card := by
    by_cases zero : s = ∅
    · subst s
      let nonempty := (univ : Finset (Finset (Fin 6))).erase ∅
      have agree : (∑ s ∈ nonempty, (fiber C s).card) = ∑ s ∈ nonempty, (fiber D s).card :=
        sum_congr rfl fun s hs => counts_ne s (ne_of_mem_erase hs)
      have hc := sum_erase_add univ (fun s => (fiber C s).card) (mem_univ ∅)
      have hd := sum_erase_add univ (fun s => (fiber D s).card) (mem_univ ∅)
      rw [sum_fibers] at hc hd
      change (∑ s ∈ nonempty, (fiber C s).card) + (fiber C ∅).card = n at hc
      change (∑ s ∈ nonempty, (fiber D s).card) + (fiber D ∅).card = n at hd
      omega
    · exact counts_ne s zero
  let match_card (s : Finset (Fin 6)) : Fintype.card ↥(fiber C s) = Fintype.card ↥(fiber D s) := by
    rw [Fintype.card_coe, Fintype.card_coe, all_counts]
  let fibers (s : Finset (Fin 6)) : ↥(fiber C s) ≃ ↥(fiber D s) :=
    Fintype.equivOfCardEq (match_card s)
  let as_fiber (W : Columns n) (s : Finset (Fin 6)) : {p // W p = s} ≃ ↥(fiber W s) :=
    Equiv.subtypeEquivProp (funext fun p => propext (mem_fiber W s p).symm)
  let mapped (s : Finset (Fin 6)) : {p // C p = s} ≃ {p // D p = s} :=
    ((as_fiber C s).trans (fibers s)).trans (as_fiber D s).symm
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv C).symm.trans
      ((Equiv.sigmaCongrRight mapped).trans (Equiv.sigmaFiberEquiv D))
  exact ⟨e, fun p => (mapped (C p) ⟨p, rfl⟩).property⟩

private def moveRows (C : Columns 19) (e : Equiv.Perm (Fin 6)) : Columns 19 :=
  fun p => (C p).map e.toEmbedding

private lemma row_bounds_after_permutation (C : Columns 19)
    (rows : ∀ a, (univ.filter fun p => a ∈ C p).card = 5)
    (e : Equiv.Perm (Fin 6)) (a : Fin 6) :
    (univ.filter fun p => a ∈ moveRows C e p).card = 5 := by
  have same : (univ.filter fun p => a ∈ moveRows C e p) =
      univ.filter fun p => e.symm a ∈ C p := by
    ext p
    simp only [moveRows, mem_filter, mem_map_equiv]
  rw [same, rows]

private lemma overlap_after_permutation (C : Columns 19)
    (pairwise : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (e : Equiv.Perm (Fin 6)) (p q : Fin 19) (ne : p ≠ q) :
    (moveRows C e p ∩ moveRows C e q).card ≤ 1 := by
  have same : moveRows C e p ∩ moveRows C e q = (C p ∩ C q).map e.toEmbedding := by
    ext a
    simp only [moveRows, mem_inter, mem_map_equiv]
  rw [same, card_map]
  exact pairwise p q ne

private lemma layout_after_permutation (C : Columns 19) (e : Equiv.Perm (Fin 6)) :
    layoutOf (moveRows C e) = (layoutOf C).image (Finset.map e.toEmbedding) := by
  have same : shared (moveRows C e) = shared C := by
    ext p
    simp only [shared, mem_filter, moveRows, card_map]
  unfold layoutOf
  rw [same, image_image]
  rfl

private def mask (s : Finset (Fin 6)) : Nat := ∑ a ∈ s, 2 ^ a.val

private def decode (n : Nat) : Finset (Fin 6) := univ.filter fun a => n.testBit a.val

set_option maxRecDepth 4096 in
private theorem decode_mask : ∀ s, decode (mask s) = s := by decide +kernel

private def dMasks : List (List Nat) :=
  [[3,5,6,9,10,17,20,44,50,1,2,4,8,8,16,16,32,32,32],
   [3,5,6,9,10,17,28,36,50,1,2,4,8,8,16,16,32,32,32],
   [3,5,6,9,17,24,33,42,52,2,2,4,4,8,8,16,16,32,32],
   [3,5,6,9,17,26,34,40,52,1,2,4,4,8,8,16,16,32,32],
   [3,5,6,9,18,24,36,42,49,1,2,4,4,8,8,16,16,32,32]]

private def canonical (i : Fin 5) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 => ((dMasks[i.val]!)[p.val]!).testBit a.val

private def patterns : List (List Nat) :=
  [[3,5,6,9,10,17,20,44,50],
   [3,5,6,9,10,17,28,36,50],
   [3,5,6,9,17,24,33,42,52],
   [3,5,6,9,17,26,34,40,52],
   [3,5,6,9,18,24,36,42,49]]

set_option maxRecDepth 4096 in
private theorem canonical_rows (i : Fin 5) :
    ∀ a : Fin 6, (univ.filter fun p => a ∈ canonical i p).card = 5 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem canonical_overlap (i : Fin 5) :
    ∀ p q : Fin 19, p ≠ q → (canonical i p ∩ canonical i q).card ≤ 1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem canonical_masks (i : Fin 5) :
    (layoutOf (canonical i)).image mask = (patterns[i.val]!).toFinset := by
  fin_cases i <;> decide +kernel

private theorem match_columns (C : Columns 19) (e : Equiv.Perm (Fin 6)) (i : Fin 5)
    (rows : ∀ a, (univ.filter fun p => a ∈ C p).card = 5)
    (overlap : ∀ p q, p ≠ q → (C p ∩ C q).card ≤ 1)
    (coded : (layoutOf C).image (fun X => mask (X.map e.toEmbedding)) =
      (patterns[i.val]!).toFinset) :
    ∃ π : Equiv.Perm (Fin 19), ∀ p, (C (π p)).map e.toEmbedding = canonical i p := by
  have images : (layoutOf (moveRows C e)).image mask = (layoutOf (canonical i)).image mask := by
    rw [layout_after_permutation, image_image, canonical_masks]
    exact coded
  have same : layoutOf (moveRows C e) = layoutOf (canonical i) := by
    have recover (s : Finset (Finset (Fin 6))) : (s.image mask).image decode = s := by
      rw [image_image]
      calc
        _ = s.image id := image_congr (fun a _ => decode_mask a)
        _ = s := image_id
    simpa only [recover] using congrArg (Finset.image decode) images
  obtain ⟨π, matched⟩ := relabel_columns (moveRows C e) (canonical i)
    (overlap_after_permutation C overlap e) (canonical_overlap i)
    (row_bounds_after_permutation C rows e) (canonical_rows i) same
  exact ⟨π.symm, fun p => by simpa only [Equiv.apply_symm_apply, moveRows] using (matched (π.symm p)).symm⟩

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Incidence := Rows → Points → Bool

private def heavyInside (M : Incidence) (p : Fin 19) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inl p) = true

private def heavyOutside (M : Incidence) (q : Fin 92) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) (.inr q) = true

private def mediumDegree (M : Incidence) (p : Points) : Nat :=
  (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card

private def Valid (M : Incidence) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, mediumDegree M (.inl p) + 2 * (heavyInside M p).card = 9) ∧
  (∀ p : Fin 92, mediumDegree M (.inr p) + 2 * (heavyOutside M p).card = 4)

private def relabel (M : Incidence) (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37))
    (r : Equiv.Perm (Fin 68)) (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) : Incidence :=
  fun l p => M (Equiv.sumCongr e (Equiv.sumCongr f r) l) (Equiv.sumCongr π ε p)

private lemma card_relabel {α : Type} [Fintype α] (e : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => P (e x)).card = (univ.filter P).card := by
  have mapped := filter_map (s := univ) (p := P) (f := e.toEmbedding)
  rw [map_univ_equiv] at mapped
  rw [mapped, card_map]
  rfl

private lemma unique_relabel {α : Type} (e : Equiv.Perm α) {P : α → Prop}
    (h : ∃! x, P x) : ∃! x, P (e x) := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨e.symm x, by simpa only [Equiv.apply_symm_apply] using hx, ?_⟩
  intro y hy
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using hu (e y) hy

private theorem relabel_valid {M : Incidence} (h : Valid M)
    (e : Equiv.Perm (Fin 6)) (f : Equiv.Perm (Fin 37)) (r : Equiv.Perm (Fin 68))
    (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) :
    Valid (relabel M e f r π ε) := by
  rcases h with ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  let row := Equiv.sumCongr e (Equiv.sumCongr f r)
  let col := Equiv.sumCongr π ε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; exact (card_relabel col (fun p => M (row l) p = true)).trans (rows (row l))
  · intro p; exact (card_relabel row (fun l => M l (col p) = true)).trans (cols (col p))
  · intro l m ne; exact unique_relabel col (rowPairs (row l) (row m) (row.injective.ne ne))
  · intro p q ne; exact unique_relabel row (colPairs (col p) (col q) (col.injective.ne ne))
  · intro a; exact (card_relabel π (fun p => M (.inl (e a)) (.inl p) = true)).trans (five (e a))
  · intro b; exact (card_relabel π (fun p => M (.inr (.inl (f b))) (.inl p) = true)).trans (three (f b))
  · intro c; exact (card_relabel π (fun p => M (.inr (.inr (r c))) (.inl p) = true)).trans (one (r c))
  · intro p
    have hB : mediumDegree (relabel M e f r π ε) (.inl p) = mediumDegree M (.inl (π p)) :=
      card_relabel f (fun b => M (.inr (.inl b)) (.inl (π p)) = true)
    have hA : (heavyInside (relabel M e f r π ε) p).card = (heavyInside M (π p)).card :=
      card_relabel e (fun a => M (.inl a) (.inl (π p)) = true)
    rw [hB, hA]
    exact inside (π p)
  · intro q
    have hB : mediumDegree (relabel M e f r π ε) (.inr q) = mediumDegree M (.inr (ε q)) :=
      card_relabel f (fun b => M (.inr (.inl b)) (.inr (ε q)) = true)
    have hA : (heavyOutside (relabel M e f r π ε) q).card = (heavyOutside M (ε q)).card :=
      card_relabel e (fun a => M (.inl a) (.inr (ε q)) = true)
    rw [hB, hA]
    exact outside (ε q)

private theorem heavyInside_relabel {M : Incidence} (e : Equiv.Perm (Fin 6))
    (f : Equiv.Perm (Fin 37)) (r : Equiv.Perm (Fin 68)) (π : Equiv.Perm (Fin 19))
    (ε : Equiv.Perm (Fin 92)) (p : Fin 19) :
    heavyInside (relabel M e.symm f r π ε) p = (heavyInside M (π p)).map e.toEmbedding := by
  ext a
  rw [mem_map_equiv]
  simp only [heavyInside, relabel, mem_filter, mem_univ, true_and, Equiv.sumCongr_apply, Sum.map_inl]

private theorem column_overlap {M : Incidence} (h : Valid M) :
    ∀ p q : Fin 19, p ≠ q → (heavyInside M p ∩ heavyInside M q).card ≤ 1 := by
  intro p q ne
  apply card_le_one.mpr
  intro a ha b hb
  have hits (x : Fin 6) (hx : x ∈ heavyInside M p ∩ heavyInside M q) :
      M (.inl x) (.inl p) = true ∧ M (.inl x) (.inl q) = true := by
    obtain ⟨hp, hq⟩ := mem_inter.mp hx
    exact ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have unique := h.2.2.2.1 (.inl p) (.inl q) (Sum.inl_injective.ne ne)
  exact Sum.inl.inj (unique.unique (hits a ha) (hits b hb))

private lemma card_filter_sum {X Y : Type} [Fintype X] [Fintype Y]
    (P : X ⊕ Y → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun x => P (.inl x)).card +
      (univ.filter fun y => P (.inr y)).card := by
  have parts : univ.filter P = (univ.filter fun x => P (.inl x)).disjSum
      (univ.filter fun y => P (.inr y)) := by
    ext l
    cases l <;> simp [mem_filter]
  rw [parts, card_disjSum]

private theorem exterior_layout (C : Columns 19) (D : Columns 92)
    (maxTwo : ∀ q, (D q).card ≤ 2)
    (rowMeet : ∀ a b : Fin 6, a ≠ b → ∃! x : Fin 19 ⊕ Fin 92,
      Sum.elim (fun p => a ∈ C p ∧ b ∈ C p) (fun q => a ∈ D q ∧ b ∈ D q) x) :
    layoutOf D = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ C p) := by
  ext T
  constructor
  · intro on
    obtain ⟨q, hq, rfl⟩ := mem_image.mp on
    have isPair : (D q).card = 2 := le_antisymm (maxTwo q) (mem_filter.mp hq).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, isPair⟩, ?_⟩
    intro p cover
    obtain ⟨a, b, diff, form⟩ := card_eq_two.mp isPair
    have in_a : a ∈ D q := form ▸ mem_insert_self _ _
    have in_b : b ∈ D q := form ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨_, _, only⟩ := rowMeet a b diff
    have same := (only (.inl p) ⟨cover in_a, cover in_b⟩).trans (only (.inr q) ⟨in_a, in_b⟩).symm
    cases same
  · intro on
    obtain ⟨allowed, noAlready⟩ := mem_filter.mp on
    have pair := (mem_powersetCard.mp allowed).2
    obtain ⟨a, b, diff, rfl⟩ := card_eq_two.mp pair
    obtain ⟨point, seen, _⟩ := rowMeet a b diff
    cases point with
    | inl p =>
      exact False.elim (noAlready p (insert_subset_iff.mpr
        ⟨seen.1, singleton_subset_iff.mpr seen.2⟩))
    | inr q =>
      have inside : {a, b} ⊆ D q := insert_subset_iff.mpr
        ⟨seen.1, singleton_subset_iff.mpr seen.2⟩
      have exactPair : {a, b} = D q := eq_of_subset_of_card_le inside ((maxTwo q).trans_eq pair.symm)
      exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, by
        rw [← exactPair, pair]⟩, exactPair.symm⟩

private theorem exterior_relabel (C : Columns 19) (D E : Columns 92)
    (maxTwo : ∀ q, (D q).card ≤ 2)
    (rowMeet : ∀ a b : Fin 6, a ≠ b → ∃! x : Fin 19 ⊕ Fin 92,
      Sum.elim (fun p => a ∈ C p ∧ b ∈ C p) (fun q => a ∈ D q ∧ b ∈ D q) x)
    (d_overlap : ∀ p q, p ≠ q → (D p ∩ D q).card ≤ 1)
    (e_overlap : ∀ p q, p ≠ q → (E p ∩ E q).card ≤ 1)
    (d_row : ∀ a, (univ.filter fun p => a ∈ D p).card = 6)
    (e_row : ∀ a, (univ.filter fun p => a ∈ E p).card = 6)
    (chosen : layoutOf E = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ C p)) :
    ∃ e : Equiv.Perm (Fin 92), ∀ p, D (e p) = E p := by
  obtain ⟨e, aligned⟩ := relabel_columns D E d_overlap e_overlap d_row e_row
    ((exterior_layout C D maxTwo rowMeet).trans chosen.symm)
  exact ⟨e.symm, fun p => by simpa only [Equiv.apply_symm_apply] using (aligned (e.symm p)).symm⟩

private theorem align_colors {n k : Nat} (f g : Fin n → Fin k)
    (counts : ∀ a, (univ.filter fun i => f i = a).card =
      (univ.filter fun i => g i = a).card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, f (e i) = g i := by
  classical
  let fFib (h : Fin n → Fin k) (a : Fin k) : {i // h i = a} ≃ ↥(univ.filter fun i => h i = a) :=
    Equiv.subtypeEquivProp (funext fun i => propext (by simp))
  let matched (a : Fin k) : {i // g i = a} ≃ {i // f i = a} :=
    (fFib g a).trans ((Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, counts])).trans (fFib f a).symm)
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight matched).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨e, fun i => (matched (g i) ⟨i, rfl⟩).property⟩

private theorem normalize_one_hits {n k : Nat} (M : Fin n → Fin k → Bool)
    (g : Fin n → Fin k)
    (one : ∀ i, (univ.filter fun a => M i a = true).card = 1)
    (counts : ∀ a, (univ.filter fun i => M i a = true).card =
      (univ.filter fun i => g i = a).card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i a, M (e i) a = decide (g i = a) := by
  classical
  let f (i : Fin n) := (card_eq_one.mp (one i)).choose
  have chosen (i : Fin n) : (univ.filter fun a => M i a = true) = {f i} :=
    (card_eq_one.mp (one i)).choose_spec
  have hit (i : Fin n) (a : Fin k) : M i a = true ↔ f i = a := by
    have share : a ∈ univ.filter (fun a => M i a = true) ↔ M i a = true := by simp
    rw [← share, chosen, mem_singleton, eq_comm]
  have together (a : Fin k) : (univ.filter fun i => f i = a).card =
      (univ.filter fun i => g i = a).card := by
    have same : (univ.filter fun i => f i = a) = (univ.filter fun i => M i a = true) := by
      ext i; simp only [mem_filter, hit]
    rw [same, counts]
  obtain ⟨e, h⟩ := align_colors f g together
  refine ⟨e, fun i a => Bool.eq_iff_iff.mpr ?_⟩
  simp only [hit, h, decide_eq_true_eq]

private theorem reorder_outer_matrices (M : Incidence)
    (E : Columns 92) (g : Fin 68 → Fin 19)
    (h : Valid M)
    (eOverlap : ∀ p q, p ≠ q → (E p ∩ E q).card ≤ 1)
    (eSizes : ∀ a, (univ.filter fun p => a ∈ E p).card = 6)
    (eForm : layoutOf E = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ heavyInside M p))
    (gSizes : ∀ p, (univ.filter fun c => g c = p).card = (heavyInside M p).card + 2) :
    ∃ (ε : Equiv.Perm (Fin 92)) (ρ : Equiv.Perm (Fin 68)),
      (∀ q, heavyOutside M (ε q) = E q) ∧
      (∀ c p, M (.inr (.inr (ρ c))) (.inl p) = decide (g c = p)) := by
  rcases h with ⟨rows, cols, rowPairs, colPairs, five, _, one, inner, outer⟩
  have maxTwo (q : Fin 92) : (heavyOutside M q).card ≤ 2 := by
    have hq := outer q; omega
  have heavyMeet (a b : Fin 6) (ne : a ≠ b) : ∃! x : Points, Sum.elim
      (fun p => a ∈ heavyInside M p ∧ b ∈ heavyInside M p)
      (fun q => a ∈ heavyOutside M q ∧ b ∈ heavyOutside M q) x := by
    have form (x : Points) : Sum.elim
        (fun p => a ∈ heavyInside M p ∧ b ∈ heavyInside M p)
        (fun q => a ∈ heavyOutside M q ∧ b ∈ heavyOutside M q) x ↔
        M (.inl a) x = true ∧ M (.inl b) x = true := by
      cases x <;> simp [heavyInside, heavyOutside]
    simp_rw [form]
    exact rowPairs (.inl a) (.inl b) (fun eq => ne (Sum.inl.inj eq))
  have extOverlap (p q : Fin 92) (ne : p ≠ q) : (heavyOutside M p ∩ heavyOutside M q).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have both (c : Fin 6) (hc : c ∈ heavyOutside M p ∩ heavyOutside M q) :
        M (.inl c) (.inr p) = true ∧ M (.inl c) (.inr q) = true := by
      simpa [heavyOutside] using hc
    obtain ⟨_, _, unique⟩ := colPairs (.inr p) (.inr q) (fun eq => ne (Sum.inr.inj eq))
    exact Sum.inl.inj ((unique (.inl a) (both a ha)).trans (unique (.inl b) (both b hb)).symm)
  have outsideSix (a : Fin 6) : (univ.filter fun q => a ∈ heavyOutside M q).card = 6 := by
    have total := rows (.inl a)
    rw [card_filter_sum, five a] at total
    simpa [heavyOutside] using
      (show (univ.filter fun q : Fin 92 => M (.inl a) (.inr q) = true).card = 6 by omega)
  have shortLabels (p : Fin 19) :
      (univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p) = true).card =
        (univ.filter fun c => g c = p).card := by
    rw [gSizes]
    have total := cols (.inl p)
    rw [card_filter_sum] at total
    have split : (univ.filter fun d : Fin 37 ⊕ Fin 68 => M (.inr d) (.inl p) = true).card =
        mediumDegree M (.inl p) +
          (univ.filter fun c : Fin 68 => M (.inr (.inr c)) (.inl p) = true).card :=
      card_filter_sum (fun d => M (.inr d) (.inl p) = true)
    rw [split] at total
    have balanced := inner p
    dsimp only [heavyInside, mediumDegree] at *
    omega
  obtain ⟨ε, extForm⟩ := exterior_relabel (heavyInside M) (heavyOutside M) E
    maxTwo heavyMeet extOverlap eOverlap outsideSix eSizes eForm
  obtain ⟨ρ, oneForm⟩ := normalize_one_hits (fun c p => M (.inr (.inr c)) (.inl p)) g one shortLabels
  exact ⟨ε, ρ, extForm, oneForm⟩

private def extMissing : List (List Nat) :=
  [[33,24], [33,40], [18,12], [33,12], [12,20]]

private def extCounts : List (List Nat) :=
  [[5,6,6,5,5,5], [5,6,6,5,6,4], [6,5,5,5,5,6], [5,6,5,5,6,5], [6,6,4,5,5,6]]

private def eMaskList (i : Fin 5) : List Nat :=
  extMissing[i.val]! ++ (List.finRange 6).flatMap fun a =>
    List.replicate ((extCounts[i.val]!)[a.val]!) (2 ^ a.val)

private def canonicalExt (i : Fin 5) (q : Fin 92) : Finset (Fin 6) :=
  univ.filter fun a : Fin 6 => ((eMaskList i).getD q.val 0).testBit a.val

private def canonicalG (i : Fin 5) (c : Fin 68) : Fin 19 :=
  ((List.finRange 19).flatMap fun p => List.replicate ((canonical i p).card + 2) p)[c.val]!

private lemma canonicalExt_card_le_one (i : Fin 5) (q : Fin 92) (hq : 2 ≤ q.val) :
    (canonicalExt i q).card ≤ 1 := by
  revert q hq
  fin_cases i <;> decide +kernel

private lemma canonicalExt_pair_overlap (i : Fin 5) :
    (canonicalExt i 0 ∩ canonicalExt i 1).card ≤ 1 := by
  fin_cases i <;> decide +kernel

private lemma canonicalExt_overlap (i : Fin 5) (p q : Fin 92) (hpq : p ≠ q) :
    (canonicalExt i p ∩ canonicalExt i q).card ≤ 1 := by
  by_cases hp : 2 ≤ p.val
  · exact (card_le_card inter_subset_left).trans (canonicalExt_card_le_one i p hp)
  · by_cases hq : 2 ≤ q.val
    · exact (card_le_card inter_subset_right).trans (canonicalExt_card_le_one i q hq)
    · have h01 : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
        have hp' : p.val = 0 ∨ p.val = 1 := by omega
        have hq' : q.val = 0 ∨ q.val = 1 := by omega
        rcases hp' with hp0 | hp1 <;> rcases hq' with hq0 | hq1
        · exact absurd (Fin.ext (hp0.trans hq0.symm)) hpq
        · exact Or.inl ⟨Fin.ext hp0, Fin.ext hq1⟩
        · exact Or.inr ⟨Fin.ext hp1, Fin.ext hq0⟩
        · exact absurd (Fin.ext (hp1.trans hq1.symm)) hpq
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact canonicalExt_pair_overlap i
      · rw [inter_comm]; exact canonicalExt_pair_overlap i

set_option maxRecDepth 4096 in
private lemma canonicalExt_rows (i : Fin 5) :
    ∀ a : Fin 6, (univ.filter fun q => a ∈ canonicalExt i q).card = 6 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma canonicalExt_layout (i : Fin 5) :
    layoutOf (canonicalExt i) = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ canonical i p) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma canonicalG_cards (i : Fin 5) :
    ∀ p : Fin 19, (univ.filter fun c => canonicalG i c = p).card = (canonical i p).card + 2 := by
  fin_cases i <;> decide +kernel

private lemma triple_medium_lines {M : Incidence} {i : Fin 5} (h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p) (t : Fin 19) (ht3 : (canonical i t).card = 3) :
    ∃ (b0 b1 b2 : Fin 37) (P : Fin 37 → Finset (Fin 19)),
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      (∀ b, P b = (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), M (.inr (.inl b)) (.inl t) = true ∧ (P b).card = 2) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ p ∈ P b,
        p ≠ t ∧ Disjoint (canonical i t) (canonical i p)) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ u ∈ P b, ∀ v ∈ P b, u ≠ v →
        Disjoint (canonical i u) (canonical i v)) ∧
      Disjoint (P b0) (P b1) ∧ Disjoint (P b0) (P b2) ∧ Disjoint (P b1) (P b2) := by
  rcases h with ⟨_, _, rowPairs, _, _, three, _, inside, _⟩
  let Bt := univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl t) = true
  have hBtCard : Bt.card = 3 := by
    have ht := inside t
    change Bt.card + 2 * (heavyInside M t).card = 9 at ht
    rw [hc t, ht3] at ht
    omega
  obtain ⟨b0, b1, b2, h01, h02, h12, hBeq⟩ := card_eq_three.mp hBtCard
  let P (b : Fin 37) : Finset (Fin 19) :=
    (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t
  have hmem : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), M (.inr (.inl b)) (.inl t) = true := by
    intro b hb; rw [← hBeq, mem_filter] at hb; exact hb.2
  have hdisjPts (b : Fin 37) (u v : Fin 19) (huv : u ≠ v)
      (hbu : M (.inr (.inl b)) (.inl u) = true) (hbv : M (.inr (.inl b)) (.inl v) = true) :
      Disjoint (canonical i u) (canonical i v) := by
    rw [disjoint_left]
    intro a hau hav
    have haU : M (.inl a) (.inl u) = true := by rw [← hc u] at hau; exact (mem_filter.mp hau).2
    have haV : M (.inl a) (.inl v) = true := by rw [← hc v] at hav; exact (mem_filter.mp hav).2
    have heq := (rowPairs (.inl a) (.inr (.inl b)) (by simp)).unique ⟨haU, hbu⟩ ⟨haV, hbv⟩
    exact huv (Sum.inl.inj heq)
  have hdisjPair (b b' : Fin 37) (hb : b ∈ ({b0, b1, b2} : Finset (Fin 37)))
      (hb' : b' ∈ ({b0, b1, b2} : Finset (Fin 37))) (hne : b ≠ b') : Disjoint (P b) (P b') := by
    rw [disjoint_left]
    intro p hp hp'
    have hpt : p ≠ t := (mem_erase.mp hp).1
    have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
    have hb'p : M (.inr (.inl b')) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp').2).2
    have heq := (rowPairs (.inr (.inl b)) (.inr (.inl b')) (by simp [hne])).unique
      ⟨hmem b hb, hmem b' hb'⟩ ⟨hbp, hb'p⟩
    exact hpt (Sum.inl.inj heq).symm
  refine ⟨b0, b1, b2, P, h01, h02, h12, fun _ => rfl, ?_, ?_, ?_,
    hdisjPair b0 b1 (by simp) (by simp) h01,
    hdisjPair b0 b2 (by simp) (by simp) h02,
    hdisjPair b1 b2 (by simp) (by simp) h12⟩
  · intro b hb
    have hbt := hmem b hb
    have htm : t ∈ univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true :=
      mem_filter.mpr ⟨mem_univ _, hbt⟩
    refine ⟨hbt, ?_⟩
    dsimp only [P]
    rw [card_erase_of_mem htm, three b]
  · intro b hb p hp
    have hpt : p ≠ t := (mem_erase.mp hp).1
    have hbp : M (.inr (.inl b)) (.inl p) = true := (mem_filter.mp (mem_erase.mp hp).2).2
    exact ⟨hpt, hdisjPts b t p hpt.symm (hmem b hb) hbp⟩
  · intro b hb u hu v hv huv
    exact hdisjPts b u v huv (mem_filter.mp (mem_erase.mp hu).2).2 (mem_filter.mp (mem_erase.mp hv).2).2

private lemma triple_cover_nbrs {i : Fin 5} {t : Fin 19} {P0 P1 P2 : Finset (Fin 19)}
    (nbrs : Finset (Fin 19)) (hnbr : nbrs.card = 6)
    (h0 : P0.card = 2) (h1 : P1.card = 2) (h2 : P2.card = 2)
    (d01 : Disjoint P0 P1) (d02 : Disjoint P0 P2) (d12 : Disjoint P1 P2)
    (s0 : ∀ p ∈ P0, p ≠ t ∧ Disjoint (canonical i t) (canonical i p))
    (s1 : ∀ p ∈ P1, p ≠ t ∧ Disjoint (canonical i t) (canonical i p))
    (s2 : ∀ p ∈ P2, p ≠ t ∧ Disjoint (canonical i t) (canonical i p))
    (hdef : nbrs = univ.filter fun p : Fin 19 => p ≠ t ∧ Disjoint (canonical i t) (canonical i p)) :
    P0 ∪ P1 ∪ P2 = nbrs := by
  have sub : P0 ∪ P1 ∪ P2 ⊆ nbrs := by
    intro p hp
    rw [hdef, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hp with hp01 | hp2
    · rcases mem_union.mp hp01 with hp0 | hp1
      · exact s0 p hp0
      · exact s1 p hp1
    · exact s2 p hp2
  apply eq_of_subset_of_card_le sub
  have d012 : Disjoint (P0 ∪ P1) P2 := disjoint_union_left.mpr ⟨d02, d12⟩
  rw [card_union_of_disjoint d012, card_union_of_disjoint d01, h0, h1, h2, hnbr]

private lemma norm_triple_setup {M : Incidence} {i : Fin 5} (h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p) (t : Fin 19) (ht3 : (canonical i t).card = 3)
    (nbrs : Finset (Fin 19)) (hnbr : nbrs.card = 6)
    (hdef : nbrs = univ.filter fun p : Fin 19 => p ≠ t ∧ Disjoint (canonical i t) (canonical i p)) :
    ∃ b0 b1 b2 : Fin 37, b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      M (.inr (.inl b0)) (.inl t) = true ∧
      M (.inr (.inl b1)) (.inl t) = true ∧
      M (.inr (.inl b2)) (.inl t) = true ∧
      let P := fun b : Fin 37 => (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t
      P b0 ∪ P b1 ∪ P b2 = nbrs ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), (P b).card = 2) ∧
      (∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ u ∈ P b, ∀ v ∈ P b, u ≠ v →
        Disjoint (canonical i u) (canonical i v)) ∧
      Disjoint (P b0) (P b1) ∧ Disjoint (P b0) (P b2) ∧ Disjoint (P b1) (P b2) := by
  obtain ⟨b0, b1, b2, P, h01, h02, h12, hPeq, hmem, hsub, hdisj, d01, d02, d12⟩ :=
    triple_medium_lines h hc t ht3
  have hPfn : P = fun b : Fin 37 => (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t :=
    funext hPeq
  subst hPfn
  have hcov := triple_cover_nbrs nbrs hnbr
    (hmem b0 (by simp)).2 (hmem b1 (by simp)).2 (hmem b2 (by simp)).2
    d01 d02 d12 (hsub b0 (by simp)) (hsub b1 (by simp)) (hsub b2 (by simp)) hdef
  exact ⟨b0, b1, b2, h01, h02, h12, (hmem b0 (by simp)).1, (hmem b1 (by simp)).1, (hmem b2 (by simp)).1,
    hcov, fun b hb => (hmem b hb).2, hdisj, d01, d02, d12⟩

private lemma pick_three {α : Type} [DecidableEq α] {b0 b1 b2 : α} {P : α → Finset (Fin 19)}
    {x : Fin 19} (hx : x ∈ P b0 ∪ P b1 ∪ P b2) :
    ∃ c0 c1 c2 : α, ({c0, c1, c2} : Finset α) = {b0, b1, b2} ∧ x ∈ P c0 := by
  rcases mem_union.mp hx with hx01 | hx2
  · rcases mem_union.mp hx01 with hx0 | hx1
    · exact ⟨b0, b1, b2, rfl, hx0⟩
    · exact ⟨b1, b0, b2, by ext z; simp; tauto, hx1⟩
  · exact ⟨b2, b0, b1, by ext z; simp; tauto, hx2⟩

private lemma pick_two {α : Type} [DecidableEq α] {b1 b2 : α} {P : α → Finset (Fin 19)}
    {x : Fin 19} (hx : x ∈ P b1 ∪ P b2) :
    ∃ c1 c2 : α, ({c1, c2} : Finset α) = {b1, b2} ∧ x ∈ P c1 := by
  rcases mem_union.mp hx with hx1 | hx2
  · exact ⟨b1, b2, rfl, hx1⟩
  · exact ⟨b2, b1, (pair_comm b1 b2).symm, hx2⟩

private lemma pair_other {P : Finset (Fin 19)} (hcard : P.card = 2) {x : Fin 19} (hx : x ∈ P) :
    ∃ y ∈ P, y ≠ x ∧ P = {x, y} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
  rcases mem_insert.mp hx with rfl | hb
  · exact ⟨b, mem_insert_of_mem (mem_singleton_self b), hab.symm, rfl⟩
  · rw [mem_singleton.mp hb]; exact ⟨a, mem_insert_self a _, hab, pair_comm a b⟩

private lemma third_pair_eq {P0 P1 P2 nbrs rest : Finset (Fin 19)}
    (hcov : P0 ∪ P1 ∪ P2 = nbrs) (h2c : P2.card = 2)
    (d02 : Disjoint P0 P2) (d12 : Disjoint P1 P2)
    (hrest : rest.card = 2) (hsub : nbrs \ (P0 ∪ P1) = rest) :
    P2 = rest := by
  apply eq_of_subset_of_card_le _ (by omega)
  intro z hz
  rw [← hsub, mem_sdiff]
  refine ⟨hcov ▸ mem_union_right _ hz, ?_⟩
  intro hu
  rcases mem_union.mp hu with h0 | h1
  · exact disjoint_left.mp d02 h0 hz
  · exact disjoint_left.mp d12 h1 hz

private lemma line_eq_triple {M : Incidence}
    (_h3 : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (b : Fin 37) {t u v : Fin 19}
    (ht : M (.inr (.inl b)) (.inl t) = true)
    (hP : (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t = {u, v}) :
    ∀ p : Fin 19, M (.inr (.inl b)) (.inl p) = decide (p = t ∨ p = u ∨ p = v) := by
  let S := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true
  have htm : t ∈ S := mem_filter.mpr ⟨mem_univ _, ht⟩
  have hSeq : S = {t, u, v} := by
    rw [← insert_erase htm]
    exact congrArg (insert t) hP
  intro p
  apply Bool.eq_iff_iff.mpr
  have hpS : M (.inr (.inl b)) (.inl p) = true ↔ p ∈ S := by simp [S]
  rw [hpS, hSeq]
  simp [decide_eq_true_eq]

private lemma lines_disjoint_at_shared_triple {M : Incidence} {i : Fin 5} (h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p) {t1 t2 : Fin 19}
    (hne : t1 ≠ t2) (hshare : ¬ Disjoint (canonical i t1) (canonical i t2)) :
    ∀ b : Fin 37, ¬ (M (.inr (.inl b)) (.inl t1) = true ∧ M (.inr (.inl b)) (.inl t2) = true) := by
  intro b ⟨hb1, hb2⟩
  rw [not_disjoint_iff] at hshare
  obtain ⟨a, ha1, ha2⟩ := hshare
  have hM1 : M (.inl a) (.inl t1) = true := by rw [← hc t1] at ha1; exact (mem_filter.mp ha1).2
  have hM2 : M (.inl a) (.inl t2) = true := by rw [← hc t2] at ha2; exact (mem_filter.mp ha2).2
  have heq := (h.2.2.1 (.inl a) (.inr (.inl b)) (by simp)).unique ⟨hM1, hb1⟩ ⟨hM2, hb2⟩
  exact hne (Sum.inl.inj heq)

private lemma exists_perm_prefix {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f : Fin k → Fin n), Function.Injective f →
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin k, σ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ = f i
  | 0, _, _, _ => ⟨1, fun i => i.elim0⟩
  | k + 1, hk, f, hf => by
    have hk' : k ≤ n := Nat.le_of_lt hk
    let f' : Fin k → Fin n := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hf' : Function.Injective f' := fun a b hab =>
      Fin.ext (Fin.mk.inj (hf hab))
    obtain ⟨σ0, hσ0⟩ := exists_perm_prefix k hk' f' hf'
    let x : Fin n := ⟨k, hk⟩
    let y : Fin n := f ⟨k, Nat.lt_succ_self k⟩
    let z : Fin n := σ0.symm y
    let σ : Equiv.Perm (Fin n) := (Equiv.swap x z).trans σ0
    refine ⟨σ, fun i => ?_⟩
    by_cases hik : i.val < k
    · let i' : Fin k := ⟨i.val, hik⟩
      have hneX : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ x := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [x] at hv
        omega
      have hneZ : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ z := by
        intro h
        have hEq := congrArg σ0 h
        rw [hσ0 i', Equiv.apply_symm_apply] at hEq
        have heqIdx : i'.val = k := Fin.mk.inj (hf hEq)
        have hlt : i'.val < k := i'.isLt
        omega
      change σ0 (Equiv.swap x z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) = f i
      rw [Equiv.swap_apply_of_ne_of_ne hneX hneZ]
      exact hσ0 i'
    · have hikv : i.val = k := by omega
      have hik' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hikv
      subst hik'
      change σ0 (Equiv.swap x z x) = y
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]

private lemma swap_preserves_canonical {i : Fin 5} {u v : Fin 19}
    (huv : canonical i u = canonical i v) (p : Fin 19) :
    canonical i (Equiv.swap u v p) = canonical i p := by
  by_cases hpu : p = u
  · subst hpu; rw [Equiv.swap_apply_left, huv]
  · by_cases hpv : p = v
    · subst hpv; rw [Equiv.swap_apply_right, huv.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne hpu hpv]

private lemma relabel_fin19_preserves {M : Incidence} {i : Fin 5} (h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p)
    (π : Equiv.Perm (Fin 19)) (hπ : ∀ p, canonical i (π p) = canonical i p) :
    Valid (relabel M 1 1 1 π 1) ∧ ∀ p, heavyInside (relabel M 1 1 1 π 1) p = canonical i p := by
  refine ⟨relabel_valid h 1 1 1 π 1, fun p => ?_⟩
  have h1 : heavyInside (relabel M 1 1 1 π 1) p = heavyInside M (π p) := by
    ext a; simp [heavyInside, relabel]
  rw [h1, hc (π p), hπ p]

private lemma P_after_perm {M : Incidence} (b : Fin 37) (t : Fin 19)
    (π : Equiv.Perm (Fin 19)) (hfix : π t = t) (p : Fin 19) :
    p ∈ (univ.filter fun q : Fin 19 => (relabel M 1 1 1 π 1) (.inr (.inl b)) (.inl q) = true).erase t ↔
      π p ∈ (univ.filter fun q : Fin 19 => M (.inr (.inl b)) (.inl q) = true).erase t := by
  simp only [mem_erase, mem_filter, mem_univ, true_and, relabel, Equiv.sumCongr_apply, Sum.map_inl]
  constructor
  · rintro ⟨hpt, hm⟩
    exact ⟨fun heq => hpt (π.injective (heq.trans hfix.symm)), hm⟩
  · rintro ⟨hpt, hm⟩
    exact ⟨fun heq => hpt (heq ▸ hfix), hm⟩

private lemma relabel_comp_fin19 (M : Incidence) (π1 π2 : Equiv.Perm (Fin 19)) :
    relabel (relabel M 1 1 1 π1 1) 1 1 1 π2 1 = relabel M 1 1 1 (π2.trans π1) 1 := by
  funext l p; cases l <;> cases p <;> simp [relabel]

private lemma relabel_row37_after (M : Incidence) (f : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) :
    relabel (relabel M 1 1 1 π 1) 1 f 1 1 1 = relabel M 1 f 1 π 1 := by
  funext l p
  rcases l with a | (b | c) <;> rcases p with p | q <;> simp [relabel]

private def triplePt (i : Fin 5) (w : Fin 2) : Fin 19 :=
  if w = 0 then match i.val with
    | 0 => 7
    | 1 => 6
    | 2 => 7
    | 3 => 5
    | _ => 7
  else 8

private def tripleNbrsList (i : Fin 5) (w : Fin 2) : List (Fin 19) :=
  let rows : List (List (List (Fin 19))) :=
    [[[0,5,9,10,14,15], [1,3,9,11,12,13]],
     [[0,9,10,16,17,18], [1,3,9,11,12,13]],
     [[1,4,11,12,15,16], [0,3,9,10,13,14]],
     [[1,9,11,12,17,18], [0,3,9,10,13,14]],
     [[1,9,11,12,15,16], [2,10,11,12,13,14]]]
  (rows.getD i.val []).getD w.val []

private def tripleNbrs (i : Fin 5) (w : Fin 2) : Finset (Fin 19) :=
  (tripleNbrsList i w).toFinset

private def tripleEdgesList (i : Fin 5) (w : Fin 2) : List (Fin 19 × Fin 19) :=
  let rows : List (List (List (Fin 19 × Fin 19))) :=
    [[[(0,14),(0,15),(5,10),(9,10),(9,14),(9,15),(10,14),(10,15),(0,14),(0,14)],
      [(1,12),(1,13),(3,11),(9,11),(9,12),(9,13),(11,12),(11,13),(1,12),(1,12)]],
     [[(0,16),(0,17),(0,18),(9,10),(9,16),(9,17),(9,18),(10,16),(10,17),(10,18)],
      [(1,12),(1,13),(3,11),(9,11),(9,12),(9,13),(11,12),(11,13),(1,12),(1,12)]],
     [[(1,15),(1,16),(4,11),(4,12),(11,15),(11,16),(12,15),(12,16),(1,15),(1,15)],
      [(0,13),(0,14),(3,9),(3,10),(9,13),(9,14),(10,13),(10,14),(0,13),(0,13)]],
     [[(1,17),(1,18),(9,11),(9,12),(9,17),(9,18),(11,17),(11,18),(12,17),(12,18)],
      [(0,13),(0,14),(3,10),(9,10),(9,13),(9,14),(10,13),(10,14),(0,13),(0,13)]],
     [[(1,15),(1,16),(9,11),(9,12),(9,15),(9,16),(11,15),(11,16),(12,15),(12,16)],
      [(2,13),(2,14),(10,11),(10,12),(10,13),(10,14),(11,13),(11,14),(12,13),(12,14)]]]
  (rows.getD i.val []).getD w.val []

private def edgePair (i : Fin 5) (w : Fin 2) (k : Fin 10) : Fin 19 × Fin 19 :=
  (tripleEdgesList i w).getD k.val (0, 0)

private def edgeSet (i : Fin 5) (w : Fin 2) (k : Fin 10) : Finset (Fin 19) :=
  let e := edgePair i w k
  {e.1, e.2}

private def edgeMask (i : Fin 5) (w : Fin 2) (k : Fin 10) : Nat :=
  let e := edgePair i w k
  (1 <<< e.1.val) ||| (1 <<< e.2.val)

private def tripleNbrMask (i : Fin 5) (w : Fin 2) : Nat :=
  (tripleNbrsList i w).foldl (fun acc p => acc ||| (1 <<< p.val)) 0

private def swapsBank (i : Fin 5) (w : Fin 2) (idx : Fin 6) : List (Fin 19 × Fin 19) :=
  let rows : List (List (List (List (Fin 19 × Fin 19)))) :=
    [[[[], [(14,15)]],
      [[], [(12,13)]]],
     [[[], [(16,17)], [(16,18)], [(17,18)], [(16,17),(17,18)], [(16,18),(17,18)]],
      [[], [(12,13)]]],
     [[[], [(15,16)], [(11,12)], [(15,16),(11,12)]],
      [[], [(13,14)], [(9,10)], [(13,14),(9,10)]]],
     [[[], [(17,18)], [(11,12)], [(17,18),(11,12)]],
      [[], [(13,14)]]],
     [[[], [(15,16)], [(11,12)], [(15,16),(11,12)]],
      [[], [(13,14)]]]]
  ((rows.getD i.val []).getD w.val []).getD idx.val []

private def targetTriples (i : Fin 5) (w : Fin 2) (s : Bool) :
    (Fin 19 × Fin 19) × (Fin 19 × Fin 19) × (Fin 19 × Fin 19) :=
  if w = 0 then match i.val with
    | 0 => ((0,14), (5,10), (9,15))
    | 1 => ((0,16), (9,17), (10,18))
    | 2 => ((1,15), (4,11), (12,16))
    | 3 => ((1,17), (9,11), (12,18))
    | _ => ((1,15), (9,11), (12,16))
  else match i.val with
    | 0 => ((1,12), (3,11), (9,13))
    | 1 => ((1,12), (3,11), (9,13))
    | 2 => ((0,13), (3,9), (10,14))
    | 3 => ((0,13), (3,10), (9,14))
    | _ => ((2,13), (10, if s then 11 else 12), (if s then 12 else 11, 14))

private def perm3 {α : Type} (x0 x1 x2 : α) : Fin 6 → α × α × α
  | 0 => (x0, x1, x2)
  | 1 => (x0, x2, x1)
  | 2 => (x1, x0, x2)
  | 3 => (x1, x2, x0)
  | 4 => (x2, x0, x1)
  | _ => (x2, x1, x0)

private def applySwaps : List (Fin 19 × Fin 19) → Fin 19 → Fin 19
  | [], p => p
  | (u, v) :: rest, p => applySwaps rest (if p = u then v else if p = v then u else p)

private def swapPerm : List (Fin 19 × Fin 19) → Equiv.Perm (Fin 19)
  | [] => 1
  | (u, v) :: rest => (Equiv.swap u v).trans (swapPerm rest)

private lemma swapPerm_eq_applySwaps (sw : List (Fin 19 × Fin 19)) (p : Fin 19) :
    swapPerm sw p = applySwaps sw p := by
  induction sw generalizing p with
  | nil => rfl
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    rw [swapPerm, applySwaps, Equiv.trans_apply, ih]
    apply congrArg (applySwaps rest)
    by_cases hpu : p = u
    · subst hpu; simp
    · by_cases hpv : p = v
      · subst hpv; simp [Equiv.swap_apply_right, if_neg hpu]
      · simp [Equiv.swap_apply_of_ne_of_ne hpu hpv, if_neg hpu, if_neg hpv]

private def pairEq (a b : Fin 19 × Fin 19) : Bool :=
  (a.1 == b.1 && a.2 == b.2) || (a.1 == b.2 && a.2 == b.1)

private def validTriple (i : Fin 5) (w : Fin 2) (k0 k1 k2 : Fin 10) : Bool :=
  let m0 := edgeMask i w k0
  let m1 := edgeMask i w k1
  let m2 := edgeMask i w k2
  (m0 &&& m1 == 0) && (m0 &&& m2 == 0) && (m1 &&& m2 == 0) &&
    ((m0 ||| m1 ||| m2) == tripleNbrMask i w)

private def matchApplies (i : Fin 5) (w : Fin 2) (k0 k1 k2 : Fin 10)
    (idx : Fin 6) (s : Bool) (perm : Fin 6) : Bool :=
  let sw := swapsBank i w idx
  let (j0, j1, j2) := perm3 k0 k1 k2 perm
  let mapPair (k : Fin 10) : Fin 19 × Fin 19 :=
    let e := edgePair i w k
    (applySwaps sw e.1, applySwaps sw e.2)
  let ts := targetTriples i w s
  pairEq (mapPair j0) ts.1 && pairEq (mapPair j1) ts.2.1 && pairEq (mapPair j2) ts.2.2

private def findWitness (i : Fin 5) (w : Fin 2) (k0 k1 k2 : Fin 10) : Fin 6 × Bool × Fin 6 :=
  ((List.finRange 6).findSome? fun idx =>
    ([false, true].findSome? fun s =>
      (List.finRange 6).findSome? fun perm =>
        if matchApplies i w k0 k1 k2 idx s perm then some (idx, s, perm) else none)).getD (0, false, 0)

set_option maxRecDepth 4096 in
private lemma triplePt_card (i : Fin 5) (w : Fin 2) :
    (canonical i (triplePt i w)).card = 3 := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma tripleNbrs_card (i : Fin 5) (w : Fin 2) :
    (tripleNbrs i w).card = 6 := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma tripleNbrs_eq (i : Fin 5) (w : Fin 2) :
    tripleNbrs i w = univ.filter fun p : Fin 19 =>
      p ≠ triplePt i w ∧ Disjoint (canonical i (triplePt i w)) (canonical i p) := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma pair_in_edgeSet (i : Fin 5) (w : Fin 2) :
    ∀ u ∈ tripleNbrs i w, ∀ v ∈ tripleNbrs i w, u ≠ v →
      Disjoint (canonical i u) (canonical i v) →
      ∃ k : Fin 10, ({u, v} : Finset (Fin 19)) = edgeSet i w k := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma mem_edgeSet_iff (i : Fin 5) (w : Fin 2) :
    ∀ (k : Fin 10) (p : Fin 19), p ∈ edgeSet i w k ↔ (edgeMask i w k).testBit p.val = true := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma mem_tripleNbrs_iff (i : Fin 5) (w : Fin 2) :
    ∀ p : Fin 19, p ∈ tripleNbrs i w ↔ (tripleNbrMask i w).testBit p.val = true := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma edgeMask_lt (i : Fin 5) (w : Fin 2) (k : Fin 10) :
    edgeMask i w k < 2 ^ 19 := by
  fin_cases i <;> fin_cases w <;> decide +revert +kernel

set_option maxRecDepth 4096 in
private lemma tripleNbrMask_lt (i : Fin 5) (w : Fin 2) :
    tripleNbrMask i w < 2 ^ 19 := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 8192 in
private lemma findWitness_ok (i : Fin 5) (w : Fin 2) :
    ∀ k0 k1 k2 : Fin 10, validTriple i w k0 k1 k2 = true →
      let res := findWitness i w k0 k1 k2
      matchApplies i w k0 k1 k2 res.1 res.2.1 res.2.2 = true := by
  fin_cases i <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma swapsBank_canonical (i : Fin 5) (w : Fin 2) (idx : Fin 6) :
    (swapsBank i w idx).all (fun uv => decide (canonical i uv.1 = canonical i uv.2)) = true := by
  fin_cases i <;> fin_cases w <;> decide +revert +kernel

set_option maxRecDepth 4096 in
private lemma swapsBank_fix_triple (i : Fin 5) (w : Fin 2) (idx : Fin 6) :
    applySwaps (swapsBank i w idx) (triplePt i w) = triplePt i w := by
  fin_cases i <;> fin_cases w <;> decide +revert +kernel

set_option maxRecDepth 4096 in
private lemma swapsBank_fix_w0 (i : Fin 5) (idx : Fin 6) :
    ∀ q : Fin 19, (q = triplePt i 0 ∨ q ∈ tripleNbrs i 0) →
      applySwaps (swapsBank i 1 idx) q = q := by
  fin_cases i <;> decide +revert +kernel

set_option maxRecDepth 4096 in
private lemma targetTriples_in_nbrs (i : Fin 5) (s : Bool) :
    let ts := targetTriples i 0 s
    ts.1.1 ∈ tripleNbrs i 0 ∧ ts.1.2 ∈ tripleNbrs i 0 ∧
    ts.2.1.1 ∈ tripleNbrs i 0 ∧ ts.2.1.2 ∈ tripleNbrs i 0 ∧
    ts.2.2.1 ∈ tripleNbrs i 0 ∧ ts.2.2.2 ∈ tripleNbrs i 0 := by
  fin_cases i <;> fin_cases s <;> decide +kernel

private lemma triple_pts_ne_and_share (i : Fin 5) :
    triplePt i 0 ≠ triplePt i 1 ∧ ¬ Disjoint (canonical i (triplePt i 0)) (canonical i (triplePt i 1)) := by
  fin_cases i <;> decide +kernel

private lemma swapPerm_canonical (i : Fin 5) :
    ∀ sw : List (Fin 19 × Fin 19),
      sw.all (fun uv => decide (canonical i uv.1 = canonical i uv.2)) = true →
      ∀ p : Fin 19, canonical i (swapPerm sw p) = canonical i p
  | [], _, p => rfl
  | (u, v) :: rest, hall, p => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [swapPerm, Equiv.trans_apply]
    rw [swapPerm_canonical i rest hall.2, swap_preserves_canonical hall.1]

private lemma validTriple_of_edges (i : Fin 5) (w : Fin 2) (k0 k1 k2 : Fin 10)
    (d01 : Disjoint (edgeSet i w k0) (edgeSet i w k1))
    (d02 : Disjoint (edgeSet i w k0) (edgeSet i w k2))
    (d12 : Disjoint (edgeSet i w k1) (edgeSet i w k2))
    (hcov : edgeSet i w k0 ∪ edgeSet i w k1 ∪ edgeSet i w k2 = tripleNbrs i w) :
    validTriple i w k0 k1 k2 = true := by
  have land_zero : ∀ a b : Fin 10, Disjoint (edgeSet i w a) (edgeSet i w b) →
      (edgeMask i w a &&& edgeMask i w b == 0) = true := by
    intro a b hab
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hm : m < 19
    · by_cases ha : (edgeMask i w a).testBit m = true
      · have hb : (edgeMask i w b).testBit m = false := by
          by_contra hnb
          have hbt : (edgeMask i w b).testBit m = true := Bool.eq_true_of_not_eq_false hnb
          exact disjoint_left.mp hab ((mem_edgeSet_iff i w a ⟨m, hm⟩).mpr ha)
            ((mem_edgeSet_iff i w b ⟨m, hm⟩).mpr hbt)
        simp [ha, hb]
      · have haf : (edgeMask i w a).testBit m = false := Bool.eq_false_of_not_eq_true ha
        simp [haf]
    · have hge : 19 ≤ m := Nat.not_lt.mp hm
      have hlt : edgeMask i w a < 2 ^ m := lt_of_lt_of_le (edgeMask_lt i w a) (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.testBit_lt_two_pow hlt, Bool.false_and]
  have hor_eq : ((edgeMask i w k0 ||| edgeMask i w k1 ||| edgeMask i w k2) == tripleNbrMask i w) = true := by
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro m
    simp only [Nat.testBit_or]
    by_cases hm : m < 19
    · apply Bool.eq_iff_iff.mpr
      rw [← mem_tripleNbrs_iff i w ⟨m, hm⟩, ← hcov]
      simp only [mem_union, mem_edgeSet_iff, Bool.or_eq_true]
    · have hge : 19 ≤ m := Nat.not_lt.mp hm
      have h0 : (edgeMask i w k0).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (edgeMask_lt i w k0) (Nat.pow_le_pow_right (by omega) hge))
      have h1 : (edgeMask i w k1).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (edgeMask_lt i w k1) (Nat.pow_le_pow_right (by omega) hge))
      have h2 : (edgeMask i w k2).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (edgeMask_lt i w k2) (Nat.pow_le_pow_right (by omega) hge))
      have hn : (tripleNbrMask i w).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (tripleNbrMask_lt i w) (Nat.pow_le_pow_right (by omega) hge))
      simp [h0, h1, h2, hn]
  simp only [validTriple, Bool.and_eq_true]
  exact ⟨⟨⟨land_zero k0 k1 d01, land_zero k0 k2 d02⟩, land_zero k1 k2 d12⟩, hor_eq⟩

private lemma edge_to_target (M : Incidence) (b : Fin 37) (t : Fin 19)
    (h3 : ∀ c : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl c)) (.inl p) = true).card = 3)
    (ht : M (.inr (.inl b)) (.inl t) = true)
    (e tpair : Fin 19 × Fin 19)
    (hP : (univ.filter fun q : Fin 19 => M (.inr (.inl b)) (.inl q) = true).erase t = {e.1, e.2})
    (σ : Equiv.Perm (Fin 19)) (hfix : σ t = t)
    (hpair : pairEq (σ e.1, σ e.2) tpair = true) :
    ∀ p : Fin 19, (relabel M 1 1 1 σ.symm 1) (.inr (.inl b)) (.inl p) =
      decide (p = t ∨ p = tpair.1 ∨ p = tpair.2) := by
  have hfix' : σ.symm t = t := by rw [Equiv.symm_apply_eq]; exact hfix.symm
  have hP' : (univ.filter fun q : Fin 19 => (relabel M 1 1 1 σ.symm 1) (.inr (.inl b)) (.inl q) = true).erase t =
      {tpair.1, tpair.2} := by
    ext q
    rw [P_after_perm b t σ.symm hfix' q, hP]
    simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    simp only [mem_insert, mem_singleton]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · rintro (hq | hq) <;>
          [exact Or.inl (by rw [← h1, ← hq, Equiv.apply_symm_apply]);
           exact Or.inr (by rw [← h2, ← hq, Equiv.apply_symm_apply])]
      · rintro (rfl | rfl) <;>
          [exact Or.inl (by rw [← h1, Equiv.symm_apply_apply]);
           exact Or.inr (by rw [← h2, Equiv.symm_apply_apply])]
    · constructor
      · rintro (hq | hq) <;>
          [exact Or.inr (by rw [← h1, ← hq, Equiv.apply_symm_apply]);
           exact Or.inl (by rw [← h2, ← hq, Equiv.apply_symm_apply])]
      · rintro (rfl | rfl) <;>
          [exact Or.inr (by rw [← h2, Equiv.symm_apply_apply]);
           exact Or.inl (by rw [← h1, Equiv.symm_apply_apply])]
  apply line_eq_triple _ b _ hP'
  · intro c
    have hre := card_relabel σ.symm (fun p : Fin 19 => M (.inr (.inl c)) (.inl p) = true)
    simpa [relabel] using hre.trans (h3 c)
  · simp [relabel, hfix', ht]

private lemma normalize_one_triple (i : Fin 5) (w : Fin 2) (M : Incidence)
    (h : Valid M) (hc : ∀ p, heavyInside M p = canonical i p) :
    ∃ (b0 b1 b2 : Fin 37) (π : Equiv.Perm (Fin 19)) (s : Bool),
      b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      (∀ p, canonical i (π p) = canonical i p) ∧
      (w = 1 → ∀ q, (q = triplePt i 0 ∨ q ∈ tripleNbrs i 0) → π q = q) ∧
      M (.inr (.inl b0)) (.inl (triplePt i w)) = true ∧
      M (.inr (.inl b1)) (.inl (triplePt i w)) = true ∧
      M (.inr (.inl b2)) (.inl (triplePt i w)) = true ∧
      let t := triplePt i w
      let ts := targetTriples i w s
      (∀ p : Fin 19, (relabel M 1 1 1 π 1) (.inr (.inl b0)) (.inl p) =
        decide (p = t ∨ p = ts.1.1 ∨ p = ts.1.2)) ∧
      (∀ p : Fin 19, (relabel M 1 1 1 π 1) (.inr (.inl b1)) (.inl p) =
        decide (p = t ∨ p = ts.2.1.1 ∨ p = ts.2.1.2)) ∧
      (∀ p : Fin 19, (relabel M 1 1 1 π 1) (.inr (.inl b2)) (.inl p) =
        decide (p = t ∨ p = ts.2.2.1 ∨ p = ts.2.2.2)) := by
  let t := triplePt i w
  let nbrs := tripleNbrs i w
  obtain ⟨b0, b1, b2, h01, h02, h12, ht0, ht1, ht2, hcov, hcards, hdisj, d01, d02, d12⟩ :=
    norm_triple_setup h hc t (triplePt_card i w) nbrs (tripleNbrs_card i w) (tripleNbrs_eq i w)
  let P : Fin 37 → Finset (Fin 19) := fun b =>
    (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).erase t
  change P b0 ∪ P b1 ∪ P b2 = nbrs at hcov
  change ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), (P b).card = 2 at hcards
  change ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ u ∈ P b, ∀ v ∈ P b, u ≠ v →
    Disjoint (canonical i u) (canonical i v) at hdisj
  change Disjoint (P b0) (P b1) at d01
  change Disjoint (P b0) (P b2) at d02
  change Disjoint (P b1) (P b2) at d12
  have find_k : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∃ k : Fin 10, P b = edgeSet i w k := by
    intro b hb
    obtain ⟨u, v, huv, hPeq⟩ := card_eq_two.mp (hcards b hb)
    have hsub : P b ⊆ nbrs := by
      rw [← hcov]
      intro z hz
      rcases by simpa using hb with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ hz)
      · exact mem_union_left _ (mem_union_right _ hz)
      · exact mem_union_right _ hz
    have huN : u ∈ nbrs := hsub (hPeq ▸ mem_insert_self u _)
    have hvN : v ∈ nbrs := hsub (hPeq ▸ mem_insert_of_mem (mem_singleton_self v))
    have huvD := hdisj b hb u (hPeq ▸ mem_insert_self u _) v (hPeq ▸ mem_insert_of_mem (mem_singleton_self v)) huv
    obtain ⟨k, hk⟩ := pair_in_edgeSet i w u huN v hvN huv huvD
    exact ⟨k, hPeq.trans hk⟩
  obtain ⟨k0, hk0⟩ := find_k b0 (by simp)
  obtain ⟨k1, hk1⟩ := find_k b1 (by simp)
  obtain ⟨k2, hk2⟩ := find_k b2 (by simp)
  rw [hk0] at d01 d02 hcov
  rw [hk1] at d01 d12 hcov
  rw [hk2] at d02 d12 hcov
  have hval := validTriple_of_edges i w k0 k1 k2 d01 d02 d12 hcov
  let res := findWitness i w k0 k1 k2
  have hmatch := findWitness_ok i w k0 k1 k2 hval
  let idx := res.1
  let s := res.2.1
  let perm := res.2.2
  let sw := swapsBank i w idx
  let σ := swapPerm sw
  have hσ_canon : ∀ p : Fin 19, canonical i (σ p) = canonical i p :=
    swapPerm_canonical i sw (swapsBank_canonical i w idx)
  have hπ_canon : ∀ p : Fin 19, canonical i (σ.symm p) = canonical i p := by
    intro p
    simpa [Equiv.apply_symm_apply] using (hσ_canon (σ.symm p)).symm
  have hfix_t : σ t = t := by
    rw [swapPerm_eq_applySwaps]; exact swapsBank_fix_triple i w idx
  have hfix_w0 : w = 1 → ∀ q, (q = triplePt i 0 ∨ q ∈ tripleNbrs i 0) → σ.symm q = q := by
    intro hw1 q hq
    subst hw1
    rw [Equiv.symm_apply_eq]
    symm
    rw [swapPerm_eq_applySwaps]
    exact swapsBank_fix_w0 i idx q hq
  let cs := perm3 b0 b1 b2 perm
  let js := perm3 k0 k1 k2 perm
  have hperm_all : ∀ q : Fin 6,
      let c := perm3 b0 b1 b2 q
      let j := perm3 k0 k1 k2 q
      c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 ∧
      M (.inr (.inl c.1)) (.inl t) = true ∧
      M (.inr (.inl c.2.1)) (.inl t) = true ∧
      M (.inr (.inl c.2.2)) (.inl t) = true ∧
      P c.1 = edgeSet i w j.1 ∧ P c.2.1 = edgeSet i w j.2.1 ∧ P c.2.2 = edgeSet i w j.2.2 := by
    intro q
    fin_cases q <;>
      exact ⟨by first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm,
        by first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm,
        by first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm,
        by first | exact ht0 | exact ht1 | exact ht2,
        by first | exact ht0 | exact ht1 | exact ht2,
        by first | exact ht0 | exact ht1 | exact ht2,
        by first | exact hk0 | exact hk1 | exact hk2,
        by first | exact hk0 | exact hk1 | exact hk2,
        by first | exact hk0 | exact hk1 | exact hk2⟩
  obtain ⟨hc01, hc02, hc12, hct0, hct1, hct2, hP0, hP1, hP2⟩ := hperm_all perm
  dsimp only [matchApplies] at hmatch
  rw [Bool.and_eq_true, Bool.and_eq_true] at hmatch
  rcases hmatch with ⟨⟨hm0, hm1⟩, hm2⟩
  simp only [← swapPerm_eq_applySwaps] at hm0 hm1 hm2
  refine ⟨cs.1, cs.2.1, cs.2.2, σ.symm, s, hc01, hc02, hc12, hπ_canon, hfix_w0, hct0, hct1, hct2, ?_, ?_, ?_⟩
  · exact edge_to_target M cs.1 t h.2.2.2.2.2.1 hct0 (edgePair i w js.1) (targetTriples i w s).1 hP0 σ hfix_t hm0
  · exact edge_to_target M cs.2.1 t h.2.2.2.2.2.1 hct1 (edgePair i w js.2.1) (targetTriples i w s).2.1 hP1 σ hfix_t hm1
  · exact edge_to_target M cs.2.2 t h.2.2.2.2.2.1 hct2 (edgePair i w js.2.2) (targetTriples i w s).2.2 hP2 σ hfix_t hm2

private lemma apply_six_lines {M : Incidence} {i : Fin 5} (_h : Valid M)
    (hc : ∀ p, heavyInside M p = canonical i p)
    (π : Equiv.Perm (Fin 19)) (hπ : ∀ p, canonical i (π p) = canonical i p)
    (N : Incidence) (hNeq : N = relabel M 1 1 1 π 1)
    (hNV : Valid N)
    (b0 b1 b2 b3 b4 b5 : Fin 37)
    (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h12 : b1 ≠ b2)
    (h34 : b3 ≠ b4) (h35 : b3 ≠ b5) (h45 : b4 ≠ b5)
    (hdisj : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ c ∈ ({b3, b4, b5} : Finset (Fin 37)), b ≠ c)
    (ts : List (Fin 19 × Fin 19 × Fin 19))
    (hl0 : ∀ p : Fin 19, N (.inr (.inl b0)) (.inl p) = decide (p = (ts[0]!).1 ∨ p = (ts[0]!).2.1 ∨ p = (ts[0]!).2.2))
    (hl1 : ∀ p : Fin 19, N (.inr (.inl b1)) (.inl p) = decide (p = (ts[1]!).1 ∨ p = (ts[1]!).2.1 ∨ p = (ts[1]!).2.2))
    (hl2 : ∀ p : Fin 19, N (.inr (.inl b2)) (.inl p) = decide (p = (ts[2]!).1 ∨ p = (ts[2]!).2.1 ∨ p = (ts[2]!).2.2))
    (hl3 : ∀ p : Fin 19, N (.inr (.inl b3)) (.inl p) = decide (p = (ts[3]!).1 ∨ p = (ts[3]!).2.1 ∨ p = (ts[3]!).2.2))
    (hl4 : ∀ p : Fin 19, N (.inr (.inl b4)) (.inl p) = decide (p = (ts[4]!).1 ∨ p = (ts[4]!).2.1 ∨ p = (ts[4]!).2.2))
    (hl5 : ∀ p : Fin 19, N (.inr (.inl b5)) (.inl p) = decide (p = (ts[5]!).1 ∨ p = (ts[5]!).2.1 ∨ p = (ts[5]!).2.2)) :
    ∃ (f : Equiv.Perm (Fin 37)),
      Valid (relabel M 1 f 1 π 1) ∧
      (∀ p, heavyInside (relabel M 1 f 1 π 1) p = canonical i p) ∧
      ∀ b : Fin 6, ∀ p : Fin 19,
        (relabel M 1 f 1 π 1) (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) =
          decide (p = (ts[b.val]!).1 ∨ p = (ts[b.val]!).2.1 ∨ p = (ts[b.val]!).2.2) := by
  let L : Fin 6 → Fin 37
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | 3 => b3
    | 4 => b4
    | _ => b5
  have h0 : L 0 = b0 := rfl
  have h1 : L 1 = b1 := rfl
  have h2 : L 2 = b2 := rfl
  have h3 : L 3 = b3 := rfl
  have h4 : L 4 = b4 := rfl
  have h5 : L 5 = b5 := rfl
  have h03 : b0 ≠ b3 := hdisj b0 (by simp) b3 (by simp)
  have h04 : b0 ≠ b4 := hdisj b0 (by simp) b4 (by simp)
  have h05 : b0 ≠ b5 := hdisj b0 (by simp) b5 (by simp)
  have h13 : b1 ≠ b3 := hdisj b1 (by simp) b3 (by simp)
  have h14 : b1 ≠ b4 := hdisj b1 (by simp) b4 (by simp)
  have h15 : b1 ≠ b5 := hdisj b1 (by simp) b5 (by simp)
  have h23 : b2 ≠ b3 := hdisj b2 (by simp) b3 (by simp)
  have h24 : b2 ≠ b4 := hdisj b2 (by simp) b4 (by simp)
  have h25 : b2 ≠ b5 := hdisj b2 (by simp) b5 (by simp)
  have hLinj : Function.Injective L := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.reduceFinMk, h0, h1, h2, h3, h4, h5] at hab ⊢
    all_goals first
      | rfl
      | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12
      | exact absurd hab h01.symm | exact absurd hab h02.symm | exact absurd hab h12.symm
      | exact absurd hab h34 | exact absurd hab h35 | exact absurd hab h45
      | exact absurd hab h34.symm | exact absurd hab h35.symm | exact absurd hab h45.symm
      | exact absurd hab h03 | exact absurd hab h04 | exact absurd hab h05
      | exact absurd hab h13 | exact absurd hab h14 | exact absurd hab h15
      | exact absurd hab h23 | exact absurd hab h24 | exact absurd hab h25
      | exact absurd hab h03.symm | exact absurd hab h04.symm | exact absurd hab h05.symm
      | exact absurd hab h13.symm | exact absurd hab h14.symm | exact absurd hab h15.symm
      | exact absurd hab h23.symm | exact absurd hab h24.symm | exact absurd hab h25.symm
  obtain ⟨f, hf⟩ := exists_perm_prefix 6 (by decide : 6 ≤ 37) L hLinj
  have hEq : relabel M 1 f 1 π 1 = relabel N 1 f 1 1 1 := by
    rw [hNeq, relabel_row37_after]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hEq]; exact relabel_valid hNV 1 f 1 1 1
  · intro p
    have : heavyInside (relabel M 1 f 1 π 1) p = heavyInside M (π p) := by
      ext a; simp [heavyInside, relabel]
    rw [this, hc (π p), hπ p]
  · intro b p
    rw [hEq]
    change N (.inr (.inl (f ⟨b.val, by omega⟩))) (.inl p) = _
    rw [hf b]
    fin_cases b
    · exact hl0 p
    · exact hl1 p
    · exact hl2 p
    · exact hl3 p
    · exact hl4 p
    · exact hl5 p

private def patternSixLines (i : Fin 5) (s : Bool) : List (Fin 19 × Fin 19 × Fin 19) :=
  let t0 := triplePt i 0
  let t1 := triplePt i 1
  let ps0 := targetTriples i 0 false
  let ps1 := targetTriples i 1 s
  [(t0, ps0.1), (t0, ps0.2.1), (t0, ps0.2.2), (t1, ps1.1), (t1, ps1.2.1), (t1, ps1.2.2)]

private lemma targetTriples_w0_indep (i : Fin 5) (s : Bool) :
    targetTriples i 0 s = targetTriples i 0 false := by
  fin_cases i <;> fin_cases s <;> rfl

private lemma normalize_triple_pairs (i : Fin 5) (M : Incidence)
    (h : Valid M) (hc : ∀ p, heavyInside M p = canonical i p) :
    ∃ (f : Equiv.Perm (Fin 37)) (π : Equiv.Perm (Fin 19)) (s : Bool),
      Valid (relabel M 1 f 1 π 1) ∧
      (∀ p, heavyInside (relabel M 1 f 1 π 1) p = canonical i p) ∧
      ∀ b : Fin 6, ∀ p : Fin 19,
        (relabel M 1 f 1 π 1) (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) =
          decide (p = ((patternSixLines i s)[b.val]!).1 ∨
            p = ((patternSixLines i s)[b.val]!).2.1 ∨ p = ((patternSixLines i s)[b.val]!).2.2) := by
  obtain ⟨b0, b1, b2, π0, s0, h01, h02, h12, hπ0_c, _, _, _, _, hM0, hM1, hM2⟩ :=
    normalize_one_triple i 0 M h hc
  rw [targetTriples_w0_indep i s0] at hM0 hM1 hM2
  let N1 := relabel M 1 1 1 π0 1
  obtain ⟨hN1V, hN1c⟩ := relabel_fin19_preserves h hc π0 hπ0_c
  obtain ⟨b3, b4, b5, π1, s, h34, h35, h45, hπ1_c, hπ1_fix, hN3, hN4, hN5, hL3, hL4, hL5⟩ :=
    normalize_one_triple i 1 N1 hN1V hN1c
  have hπ1_fix' := hπ1_fix rfl
  let N2 := relabel N1 1 1 1 π1 1
  obtain ⟨hN2V, _⟩ := relabel_fin19_preserves hN1V hN1c π1 hπ1_c
  have hN2eq : N2 = relabel M 1 1 1 (π1.trans π0) 1 := relabel_comp_fin19 M π0 π1
  have hπ_c : ∀ p, canonical i ((π1.trans π0) p) = canonical i p := by
    intro p; rw [Equiv.trans_apply, hπ0_c, hπ1_c]
  have hN012 : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), N1 (.inr (.inl b)) (.inl (triplePt i 0)) = true := by
    intro b hb
    rcases by simpa using hb with rfl | rfl | rfl
    · simp [N1, hM0]
    · simp [N1, hM1]
    · simp [N1, hM2]
  have hN345 : ∀ c ∈ ({b3, b4, b5} : Finset (Fin 37)), N1 (.inr (.inl c)) (.inl (triplePt i 1)) = true := by
    intro c hc'
    rcases by simpa using hc' with rfl | rfl | rfl <;> assumption
  have hdisj : ∀ b ∈ ({b0, b1, b2} : Finset (Fin 37)), ∀ c ∈ ({b3, b4, b5} : Finset (Fin 37)), b ≠ c := by
    intro b hb c hc' heq
    subst heq
    have ⟨hne, hsh⟩ := triple_pts_ne_and_share i
    exact lines_disjoint_at_shared_triple hN1V hN1c hne hsh b ⟨hN012 b hb, hN345 b hc'⟩
  have keep_w0 : ∀ b : Fin 37, ∀ u v : Fin 19, u ∈ tripleNbrs i 0 → v ∈ tripleNbrs i 0 →
      (∀ p : Fin 19, N1 (.inr (.inl b)) (.inl p) = decide (p = triplePt i 0 ∨ p = u ∨ p = v)) →
      ∀ p : Fin 19, N2 (.inr (.inl b)) (.inl p) = decide (p = triplePt i 0 ∨ p = u ∨ p = v) := by
    intro b u v hu hv hN1b p
    change N1 (.inr (.inl b)) (.inl (π1 p)) = _
    rw [hN1b (π1 p)]
    have ft : π1 (triplePt i 0) = triplePt i 0 := hπ1_fix' _ (Or.inl rfl)
    have fu : π1 u = u := hπ1_fix' _ (Or.inr hu)
    have fv : π1 v = v := hπ1_fix' _ (Or.inr hv)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro (hpt | hpu | hpv)
      · exact Or.inl (π1.injective (hpt.trans ft.symm))
      · exact Or.inr (Or.inl (π1.injective (hpu.trans fu.symm)))
      · exact Or.inr (Or.inr (π1.injective (hpv.trans fv.symm)))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ft
      · exact Or.inr (Or.inl fu)
      · exact Or.inr (Or.inr fv)
  obtain ⟨hin0, hin1, hin2, hin3, hin4, hin5⟩ := targetTriples_in_nbrs i false
  have hL0 := keep_w0 b0 _ _ hin0 hin1 hM0
  have hL1 := keep_w0 b1 _ _ hin2 hin3 hM1
  have hL2 := keep_w0 b2 _ _ hin4 hin5 hM2
  obtain ⟨f, hFV, hFc, hFts⟩ := apply_six_lines h hc (π1.trans π0) hπ_c N2 hN2eq hN2V
    b0 b1 b2 b3 b4 b5 h01 h02 h12 h34 h35 h45 hdisj (patternSixLines i s)
    (fun p => by simpa [patternSixLines] using hL0 p)
    (fun p => by simpa [patternSixLines] using hL1 p)
    (fun p => by simpa [patternSixLines] using hL2 p)
    (fun p => by simpa [patternSixLines] using hL3 p)
    (fun p => by simpa [patternSixLines] using hL4 p)
    (fun p => by simpa [patternSixLines] using hL5 p)
  exact ⟨f, π1.trans π0, s, hFV, hFc, hFts⟩

private lemma normalize_all (i : Fin 5) (M : Incidence)
    (h : Valid M) (hc : ∀ p, heavyInside M p = canonical i p) :
    ∃ (f : Equiv.Perm (Fin 37)) (r : Equiv.Perm (Fin 68)) (π : Equiv.Perm (Fin 19)) (ε : Equiv.Perm (Fin 92)) (s : Bool),
      let N := relabel M 1 f r π ε
      Valid N ∧
      (∀ p, heavyInside N p = canonical i p) ∧
      (∀ q, heavyOutside N q = canonicalExt i q) ∧
      (∀ c p, N (.inr (.inr c)) (.inl p) = decide (canonicalG i c = p)) ∧
      ∀ b : Fin 6, ∀ p : Fin 19,
        N (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) =
          decide (p = ((patternSixLines i s)[b.val]!).1 ∨
            p = ((patternSixLines i s)[b.val]!).2.1 ∨ p = ((patternSixLines i s)[b.val]!).2.2) := by
  obtain ⟨f, π, s, h2V, h2c, h2ts⟩ := normalize_triple_pairs i M h hc
  let M2 := relabel M 1 f 1 π 1
  have hForm : layoutOf (canonicalExt i) = ((univ : Finset (Fin 6)).powersetCard 2).filter
      (fun T => ∀ p : Fin 19, ¬ T ⊆ heavyInside M2 p) := by
    dsimp only [M2]
    simp_rw [h2c]
    exact canonicalExt_layout i
  have hGcards : ∀ p : Fin 19, (univ.filter fun c => canonicalG i c = p).card = (heavyInside M2 p).card + 2 := by
    dsimp only [M2]
    simp_rw [h2c]
    exact canonicalG_cards i
  obtain ⟨ε, ρ, hExt, hOne⟩ := reorder_outer_matrices M2 (canonicalExt i) (canonicalG i) h2V
    (canonicalExt_overlap i) (canonicalExt_rows i) hForm hGcards
  have hNeq : relabel M 1 f ρ π ε = relabel M2 1 1 ρ 1 ε := by
    funext l p; rcases l with a | (b | c) <;> rcases p with p | q <;> simp [M2, relabel]
  refine ⟨f, ρ, π, ε, s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNeq]; exact relabel_valid h2V 1 1 ρ 1 ε
  · intro p
    have he : heavyInside (relabel M 1 f ρ π ε) p = heavyInside M2 p := by
      ext a; simp [M2, heavyInside, relabel]
    exact he.trans (h2c p)
  · intro q
    have he : heavyOutside (relabel M 1 f ρ π ε) q = heavyOutside M2 (ε q) := by
      ext a; simp [M2, heavyOutside, relabel]
    exact he.trans (hExt q)
  · intro c p
    simpa [M2, relabel] using hOne c p
  · intro b p
    simpa [M2, relabel] using h2ts b p

private lemma list_getD_eq_getElem! {α : Type} [Inhabited α] (xs : List α) (k : Nat) :
    xs.getD k default = xs[k]! := by
  induction xs generalizing k with
  | nil => rfl
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k => simp [List.getD]

private lemma dMasks_getD_eq (i : Fin 5) (p : Fin 19) :
    (dMasks[i.val]!).getD p.val 0 = (dMasks[i.val]!)[p.val]! :=
  list_getD_eq_getElem! (dMasks[i.val]!) p.val

private lemma patternSixLines_getD_eq (i : Fin 5) (s : Bool) (b : Fin 6) :
    (patternSixLines i s).getD b.val (0,0,0) = (patternSixLines i s)[b.val]! :=
  list_getD_eq_getElem! (patternSixLines i s) b.val

private lemma canonical_card_eq_dMask (i : Fin 5) (p : Fin 19) :
    (univ.filter fun a : Fin 6 => ((dMasks[i.val]!).getD p.val 0).testBit a.val).card =
      (canonical i p).card := by
  congr 1; ext a
  simp only [canonical, dMasks_getD_eq, mem_filter, mem_univ, true_and]

private lemma g_getD_eq (i : Fin 5) (c : Fin 68) :
    ((List.finRange 19).flatMap fun p =>
      List.replicate ((univ.filter fun a : Fin 6 => ((dMasks[i.val]!).getD p.val 0).testBit a.val).card + 2) p).getD c.val 0 =
      canonicalG i c := by
  simp only [canonical_card_eq_dMask]
  exact list_getD_eq_getElem! _ c.val

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    let D := [3,5,6,9,10,17,20,44,50,1,2,4,8,8,16,16,32,32,32]
    let E := [33,24] ++ (List.finRange 6).flatMap fun a => List.replicate ([5,6,6,5,5,5].getD a.val 0) (2 ^ a.val)
    let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
    let T : List (Fin 19 × Fin 19 × Fin 19) := [(7,0,14),(7,5,10),(7,9,15),(8,1,12),(8,3,11),(8,9,13)]
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ a : Fin 6, ∀ p : Fin 19, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧
    (∀ a : Fin 6, ∀ q : Fin 92, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
    (∀ c : Fin 68, ∀ p : Fin 19, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
    ∀ b : Fin 6, ∀ p : Fin 19, let t := T.getD b.val (0,0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    let D := [3,5,6,9,10,17,28,36,50,1,2,4,8,8,16,16,32,32,32]
    let E := [33,40] ++ (List.finRange 6).flatMap fun a => List.replicate ([5,6,6,5,6,4].getD a.val 0) (2 ^ a.val)
    let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
    let T : List (Fin 19 × Fin 19 × Fin 19) := [(6,0,16),(6,9,17),(6,10,18),(8,1,12),(8,3,11),(8,9,13)]
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ a : Fin 6, ∀ p : Fin 19, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧
    (∀ a : Fin 6, ∀ q : Fin 92, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
    (∀ c : Fin 68, ∀ p : Fin 19, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
    ∀ b : Fin 6, ∀ p : Fin 19, let t := T.getD b.val (0,0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)

def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    let D := [3,5,6,9,17,24,33,42,52,2,2,4,4,8,8,16,16,32,32]
    let E := [18,12] ++ (List.finRange 6).flatMap fun a => List.replicate ([6,5,5,5,5,6].getD a.val 0) (2 ^ a.val)
    let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
    let T : List (Fin 19 × Fin 19 × Fin 19) := [(7,1,15),(7,4,11),(7,12,16),(8,0,13),(8,3,9),(8,10,14)]
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ a : Fin 6, ∀ p : Fin 19, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧
    (∀ a : Fin 6, ∀ q : Fin 92, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
    (∀ c : Fin 68, ∀ p : Fin 19, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
    ∀ b : Fin 6, ∀ p : Fin 19, let t := T.getD b.val (0,0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)

def H4 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ (M : R → P → Bool) (i : Fin 2) (s : Bool),
  let D := (if i = 0 then [3,5,6,9,17,26,34,40,52] else [3,5,6,9,18,24,36,42,49]) ++ [1,2,4,4,8,8,16,16,32,32]
  let E := (if i = 0 then [33,12] else [12,20]) ++ (List.finRange 6).flatMap fun a => List.replicate ((if i = 0 then [5,6,5,5,6,5] else [6,6,4,5,5,6]).getD a.val 0) (2^a.val)
  let g := (List.finRange 19).flatMap fun p => List.replicate ((univ.filter fun a : Fin 6 => (D.getD p.val 0).testBit a.val).card + 2) p
  let T : List (Fin 19 × Fin 19 × Fin 19) := if i = 0 then [(5,1,17),(5,9,11),(5,12,18),(8,0,13),(8,3,10),(8,9,14)] else [(7,1,15),(7,9,11),(7,12,16),(8,2,13),(8,10,if s then 11 else 12),(8,if s then 12 else 11,14)]
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧ (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧ (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧ (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
  (∀ a : Fin 6, ∀ p : Fin 19, M (.inl a) (.inl p) = (D.getD p.val 0).testBit a.val) ∧
  (∀ a : Fin 6, ∀ q : Fin 92, M (.inl a) (.inr q) = (E.getD q.val 0).testBit a.val) ∧
  (∀ c : Fin 68, ∀ p : Fin 19, M (.inr (.inr c)) (.inl p) = decide (g.getD c.val 0 = p)) ∧
  ∀ b : Fin 6, ∀ p : Fin 19, let t := T.getD b.val (0,0,0); M (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro noP0 noP1 noP2 noP34
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3
  dsimp only
  rintro ⟨M, rows, cols, rowPairs, colPairs, five, three, one, inside, outside, _, e, i, hi⟩
  have hV : Valid M := ⟨rows, cols, rowPairs, colPairs, five, three, one, inside, outside⟩
  have rowsC : ∀ a : Fin 6, (univ.filter fun p : Fin 19 => a ∈ heavyInside M p).card = 5 := by
    intro a; simpa [heavyInside] using five a
  have hc_fn : (fun p : Fin 19 => univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = heavyInside M := rfl
  have hi' : (layoutOf (heavyInside M)).image (fun X => mask (X.map e.toEmbedding)) = (patterns[i.val]!).toFinset := by
    rw [← hc_fn]
    simpa [layoutOf, shared, mask, patterns] using hi
  obtain ⟨π0, hπ0⟩ := match_columns (heavyInside M) e i rowsC (column_overlap hV) hi'
  let M1 := relabel M e.symm 1 1 π0 1
  have hV1 : Valid M1 := relabel_valid hV e.symm 1 1 π0 1
  have hc1 : ∀ p, heavyInside M1 p = canonical i p := by
    intro p; rw [heavyInside_relabel e 1 1 π0 1 p]; exact hπ0 p
  obtain ⟨f, r, π, ε, s, hVN, hcN, hExtN, hOneN, htsN⟩ := normalize_all i M1 hV1 hc1
  let N := relabel M1 1 f r π ε
  have hD_fin : ∀ a : Fin 6, ∀ p : Fin 19, N (.inl a) (.inl p) = ((dMasks[i.val]!).getD p.val 0).testBit a.val := by
    intro a p
    apply Bool.eq_iff_iff.mpr
    have ha : N (.inl a) (.inl p) = true ↔ a ∈ canonical i p := by
      rw [← hcN p]; simp [N, heavyInside]
    rw [ha]
    have hidx : (dMasks[i.val]!).getD p.val 0 = (dMasks[i.val]!)[p.val]! := dMasks_getD_eq i p
    rw [hidx]
    simp [canonical]
  have hE_fin : ∀ a : Fin 6, ∀ q : Fin 92, N (.inl a) (.inr q) = ((eMaskList i).getD q.val 0).testBit a.val := by
    intro a q
    apply Bool.eq_iff_iff.mpr
    have ha : N (.inl a) (.inr q) = true ↔ a ∈ canonicalExt i q := by
      rw [← hExtN q]; simp [N, heavyOutside]
    rw [ha]
    simp [canonicalExt]
  have hG_fin : ∀ c : Fin 68, ∀ p : Fin 19, N (.inr (.inr c)) (.inl p) =
      decide (((List.finRange 19).flatMap fun q =>
        List.replicate ((univ.filter fun a : Fin 6 => ((dMasks[i.val]!).getD q.val 0).testBit a.val).card + 2) q).getD c.val 0 = p) := by
    intro c p
    rw [g_getD_eq i c]
    exact hOneN c p
  have hts_fin : ∀ b : Fin 6, ∀ p : Fin 19,
      let t := (patternSixLines i s).getD b.val (0,0,0)
      N (.inr (.inl ⟨b.val, by omega⟩)) (.inl p) = decide (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) := by
    intro b p
    rw [patternSixLines_getD_eq i s b]
    exact htsN b p
  rcases hVN with ⟨Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside⟩
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i
  · exact noP0 ⟨N, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [← list_getD_eq_getElem!, eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [patternSixLines, triplePt, targetTriples] using hts_fin⟩
  · exact noP1 ⟨N, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [← list_getD_eq_getElem!, eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [patternSixLines, triplePt, targetTriples] using hts_fin⟩
  · exact noP2 ⟨N, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [← list_getD_eq_getElem!, eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [patternSixLines, triplePt, targetTriples] using hts_fin⟩
  · exact noP34 ⟨N, 0, false, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks] using hD_fin,
      by simpa [← list_getD_eq_getElem!, eMaskList, extMissing, extCounts] using hE_fin,
      by simpa [dMasks] using hG_fin,
      by simpa [patternSixLines, triplePt, targetTriples] using hts_fin⟩
  · exact noP34 ⟨N, 1, s, Nrows, Ncols, Nrp, Ncp, Nfive, Nthree, None, Ninside, Noutside,
      by simpa [dMasks, hne10] using hD_fin,
      by simpa [← list_getD_eq_getElem!, eMaskList, extMissing, extCounts, hne10] using hE_fin,
      by simpa [dMasks, hne10] using hG_fin,
      by simpa [patternSixLines, triplePt, targetTriples, hne10] using hts_fin⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
