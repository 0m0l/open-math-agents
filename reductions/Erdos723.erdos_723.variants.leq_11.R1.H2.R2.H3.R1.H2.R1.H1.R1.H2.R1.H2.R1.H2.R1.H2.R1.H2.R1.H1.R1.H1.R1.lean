import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# The diagonal secant in the two forced six-row blocks

Index the grid cells by four row stars 0 to 3 and four column stars 4 to 7.
The distinguished light row pairs cells (0,4) and (1,5). In each of the two
six-row blocks through it, inspect the light row on the off-diagonal cell
(0,5). Its partner lies in one of three explicit cells. The partner (1,4)
cannot be used in both blocks because these already share the pivot row.
-/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Finset

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
  (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
  (fun e => (Sum.inl (Sum.inl e) : P))
private def star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
  (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
  (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
private def C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev L := Fin 8 ⊕ ↥C
private def row : L → Finset P := Sum.elim star Subtype.val
private def diagA := pt 0 4 (by decide)
private def diagB := pt 1 5 (by decide)
private def intersection26 := pt 2 6 (by decide)
private def pivotSupport : Finset P := {diagA, diagB}
private def corner := pt 0 5 (by decide)
private def cross := pt 1 4 (by decide)
private def nextRow := pt 1 6 (by decide)
private def lastRow := pt 1 7 (by decide)
private def nextCol := pt 2 4 (by decide)
private def lastCol := pt 3 4 (by decide)

private def covers (t : Finset L) := ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l
private def conditions (b : ↥C) (F : Finset (Finset L)) : Prop :=
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 5 ∧
  (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ Sum.inr b ∈ t)) ∧
  (∀ t ∈ F, covers t) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
  (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
    ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t)

private def group (b : ↥C) (F : Finset (Finset L)) (i j : Fin 8) : Prop :=
  ∃ t ∈ F, t.card = 6 ∧ Sum.inr b ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t

private def marked (b : ↥C) (F : Finset (Finset L)) (i j : Fin 8) (w : P) : Prop :=
  ∃ t ∈ F, t.card = 6 ∧ Sum.inr b ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t ∧
    ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {corner,w}

private theorem row_subset (l : L) : row l ⊆ S := by
  cases l with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private theorem separate {t : Finset L} (ht : covers t) {l m : L}
    (hl : l ∈ t) (hm : m ∈ t) (hne : l ≠ m) : Disjoint (row l) (row m) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact hne ((ht p (row_subset l hp)).unique ⟨hl,hp⟩ ⟨hm,hq⟩)

private theorem has_partner {α : Type*} [DecidableEq α] {u : Finset α} {c : α}
    (hc : c ∈ u) (card : u.card = 2) : ∃ w, w ≠ c ∧ u = {c,w} := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp card
  rw [eq] at hc
  rcases mem_insert.mp hc with rfl | hc
  · exact ⟨b, ab.symm,eq⟩
  · have cb := mem_singleton.mp hc
    subst c
    exact ⟨a, ab,eq.trans (pair_comm _ _)⟩

private theorem distinct_stars {c : ↥C} {w : P} (eq : c.val = {corner,w}) :
    ∀ a, corner ∈ star a → w ∉ star a := by
  intro a ha hw
  apply (mem_sdiff.mp c.property).2
  apply mem_biUnion.mpr
  refine ⟨a,mem_univ a, mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp (mem_sdiff.mp c.property).1).2⟩⟩
  rw [eq]
  exact insert_subset ha (singleton_subset_iff.mpr hw)

set_option maxRecDepth 8192 in
private theorem corner_heavy : ∀ a : Fin 8, corner ∈ star a →
    ¬ Disjoint (star a) pivotSupport := by
  intro a ha hd
  have fiber : (univ.filter fun i : Fin 8 => corner ∈ star i) = {0,5} := by decide +kernel
  have hmem : a ∈ ({0,5} : Finset (Fin 8)) := fiber ▸ mem_filter.mpr ⟨mem_univ a, ha⟩
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact disjoint_left.mp hd (by decide +kernel : diagA ∈ star 0)
      (by decide +kernel : diagA ∈ pivotSupport)
  · exact disjoint_left.mp hd (by decide +kernel : diagB ∈ star 5)
      (by decide +kernel : diagB ∈ pivotSupport)

private def candidates (i j : Fin 8) (w : P) : Prop :=
  w ∈ S ∧ w ∉ star i ∧ w ∉ star j ∧ w ∉ pivotSupport ∧ ∀ a, corner ∈ star a → w ∉ star a

private theorem mark_group {b : ↥C} {F : Finset (Finset L)} (hb : b.val = pivotSupport)
    (ok : conditions b F) {i j : Fin 8} (hg : group b F i j) :
    ∃ w, candidates i j w ∧ marked b F i j w := by
  obtain ⟨t,ht,sizeT,piv,hi,hj⟩ := hg
  have cov := ok.2.2.2.2.1 t ht
  obtain ⟨line, ⟨line_mem,hit⟩, _⟩ := cov corner (by decide +kernel)
  cases line with
  | inl a =>
    have apart := separate cov line_mem piv (by simp)
    change Disjoint (star a) b.val at apart
    rw [hb] at apart
    exact False.elim (corner_heavy a hit apart)
  | inr c =>
    have ne : c ≠ b := by
      intro eq
      subst c
      change corner ∈ b.val at hit
      rw [hb] at hit
      exact (by decide +kernel : corner ∉ pivotSupport) hit
    have size := (mem_powersetCard.mp (mem_sdiff.mp c.property).1).2
    obtain ⟨w,_,eq⟩ := has_partner hit size
    change c.val = {corner,w} at eq
    have hw : w ∈ c.val := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have not_first := disjoint_left.mp (separate cov line_mem hi (by simp)) hw
    have not_second := disjoint_left.mp (separate cov line_mem hj (by simp)) hw
    have not_pivot := disjoint_left.mp (separate cov line_mem piv (by simpa using ne)) hw
    change w ∉ b.val at not_pivot
    rw [hb] at not_pivot
    refine ⟨w,⟨row_subset (.inr c) hw, not_first, not_second, not_pivot, distinct_stars eq⟩,
      t,ht,sizeT,piv,hi,hj,c,line_mem,eq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem left_partners : ∀ w ∈ S, w ∉ star 2 → w ∉ star 3 → w ∉ pivotSupport →
    (∀ a, corner ∈ star a → w ∉ star a) → w = cross ∨ w = nextRow ∨ w = lastRow := by
  have spread : S ⊆ star 2 ∪ star 3 ∪ pivotSupport ∪ star 0 ∪ star 5 ∪ {cross,nextRow,lastRow} := by
    decide +kernel
  intro w hs hi hj hp apart
  have h0 := apart 0 (by decide +kernel)
  have h5 := apart 5 (by decide +kernel)
  have mem := spread hs
  simp only [mem_union, mem_insert, mem_singleton] at mem
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem right_partners : ∀ w ∈ S, w ∉ star 6 → w ∉ star 7 → w ∉ pivotSupport →
    (∀ a, corner ∈ star a → w ∉ star a) → w = cross ∨ w = nextCol ∨ w = lastCol := by
  have spread : S ⊆ star 6 ∪ star 7 ∪ pivotSupport ∪ star 0 ∪ star 5 ∪ {cross,nextCol,lastCol} := by
    decide +kernel
  intro w hs hi hj hp apart
  have h0 := apart 0 (by decide +kernel)
  have h5 := apart 5 (by decide +kernel)
  have mem := spread hs
  simp only [mem_union, mem_insert, mem_singleton] at mem
  tauto

private theorem no_shared_cross {b : ↥C} {F : Finset (Finset L)} (hb : b.val = pivotSupport)
    (ok : conditions b F) : ¬ (marked b F 2 3 cross ∧ marked b F 6 7 cross) := by
  rintro ⟨⟨t,ht,_,bp,hi,_,c,hc,ec⟩,⟨u,hu,_,bq,hj,_,d,hd,ed⟩⟩
  have eq : c = d := Subtype.ext (ec.trans ed.symm)
  subst d
  have different : t ≠ u := by
    intro e
    subst u
    have apart := separate (ok.2.2.2.2.1 t ht) hi hj (by decide +kernel)
    exact disjoint_left.mp apart (by decide +kernel : intersection26 ∈ star 2)
      (by decide +kernel : intersection26 ∈ star 6)
  have same := ok.2.2.2.2.2.1 t ht u hu different (.inr b) bp (.inr c) hc bq hd
  have bc : b = c := Sum.inr.inj same
  have impossible := hb.symm.trans ((congrArg Subtype.val bc).trans ec)
  exact (by decide +kernel : pivotSupport ≠ {corner,cross}) impossible

/-- The block with row stars 2 and 3 contains the cross-diagonal secant. -/
def H1 : Prop := ¬ ∃ b : ↥C, b.val = pivotSupport ∧ ∃ F, conditions b F ∧
  marked b F 2 3 cross ∧ (marked b F 6 7 nextCol ∨ marked b F 6 7 lastCol)

/-- The off-diagonal cell in the block with stars 2 and 3 is paired to (1,6). -/
def H2 : Prop := ¬ ∃ b : ↥C, b.val = pivotSupport ∧ ∃ F, conditions b F ∧
  marked b F 2 3 nextRow ∧
  (marked b F 6 7 cross ∨ marked b F 6 7 nextCol ∨ marked b F 6 7 lastCol)

/-- The off-diagonal cell in the block with stars 2 and 3 is paired to (1,7). -/
def H3 : Prop := ¬ ∃ b : ↥C, b.val = pivotSupport ∧ ∃ F, conditions b F ∧
  marked b F 2 3 lastRow ∧
  (marked b F 6 7 cross ∨ marked b F 6 7 nextCol ∨ marked b F 6 7 lastCol)

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro first second third
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1
  dsimp only
  rintro ⟨b,hb,F,n6,n7,n8,sizes,cov,inter,joins,gl,gr⟩
  have ok : conditions b F := ⟨n6,n7,n8,sizes,cov,inter,joins⟩
  obtain ⟨w, ⟨hs,hi,hj,hp,ha⟩, mark⟩ := mark_group hb ok gl
  obtain ⟨v, ⟨hs',hi',hj',hp',ha'⟩, mark'⟩ := mark_group hb ok gr
  have right : marked b F 6 7 cross ∨ marked b F 6 7 nextCol ∨ marked b F 6 7 lastCol := by
    rcases right_partners v hs' hi' hj' hp' ha' with rfl | rfl | rfl <;> tauto
  rcases left_partners w hs hi hj hp ha with rfl | rfl | rfl
  · exact first ⟨b,hb,F,ok,mark,right.resolve_left (fun other => no_shared_cross hb ok ⟨mark,other⟩)⟩
  · exact second ⟨b,hb,F,ok,mark,right⟩
  · exact third ⟨b,hb,F,ok,mark,right⟩
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
