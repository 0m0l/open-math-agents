import OMAReductions.R_Green97_green_97_variants_simkin_R3_H2_R1
import Mathlib

/-! Credit: @bigdegenenergy.

Complete one row and column at a time, recording the two inserted cells.
Each step destroys at most nine candidate absorbers for any given cell.
-/

namespace QueensCompletion

open Finset Green97

private abbrev Cell (n : ℕ) := Fin n × Fin n

private def plus {n : ℕ} (a : Cell n) : ℤ := (a.2.val : ℤ) + a.1.val
private def minus {n : ℕ} (a : Cell n) : ℤ := (a.2.val : ℤ) - a.1.val
private def Clear {n : ℕ} (a b : Cell n) : Prop := plus a ≠ plus b ∧ minus a ≠ minus b
private def Apart {n : ℕ} (a b : Cell n) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ Clear a b
private def Good {n : ℕ} (B : Finset (Cell n)) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Apart a b

private def cross {n : ℕ} (u q : Cell n) : Cell n := (u.1, q.2)

private def Absorbs {n : ℕ} (B : Finset (Cell n)) (u q : Cell n) : Prop :=
  Clear (cross u q) (cross q u) ∧
    ∀ b ∈ B, Clear (cross u q) b ∧ Clear (cross q u) b

private def Eligible {n : ℕ} (k : ℕ) (B : Finset (Cell n)) : Prop :=
  B.card + k = n ∧ Good B ∧
    ∀ u : Cell n, ∃ S : Finset (Cell n), S ⊆ B ∧ 9*k ≤ S.card ∧
      ∀ q ∈ S, Absorbs B u q

private theorem good_insert {n : ℕ} {x : Cell n} {B : Finset (Cell n)}
    (hB : Good B) (hx : ∀ b ∈ B, Apart x b) : Good (insert x B) := by
  intro a ha b hb hab
  rw [mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  exacts [(hab rfl).elim, hx b hb,
    let h := hx a ha; ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩, hB a ha b hb hab]

private theorem coord_inj {n : ℕ} {B : Finset (Cell n)} (hB : Good B) :
    Set.InjOn Prod.fst (B : Set (Cell n)) ∧ Set.InjOn Prod.snd (B : Set (Cell n)) :=
  ⟨fun a ha b hb he => of_not_not fun h => (hB a ha b hb h).1 he,
    fun a ha b hb he => of_not_not fun h => (hB a ha b hb h).2.1 he⟩

private def bad {n : ℕ} (S : Finset (Cell n)) (u z : Cell n) : Finset (Cell n) :=
  S.filter (fun q => plus (cross u q) = plus z) ∪
  S.filter (fun q => minus (cross u q) = minus z) ∪
  S.filter (fun q => plus (cross q u) = plus z) ∪
  S.filter (fun q => minus (cross q u) = minus z)

private theorem bad_small {n : ℕ} {B S : Finset (Cell n)} (hB : Good B) (hS : S ⊆ B)
    (u z : Cell n) : (bad S u z).card ≤ 4 := by
  have ⟨hr, hc⟩ := coord_inj hB
  have (f : Cell n → ℤ) (c : ℤ) (hf : Set.InjOn f S) : (S.filter (f · = c)).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => by
      simp only [mem_filter] at ha hb; exact hf ha.1 hb.1 (ha.2.trans hb.2.symm)
  have h₁ := this (fun q => plus (cross u q)) (plus z) ?_
  have h₂ := this (fun q => minus (cross u q)) (minus z) ?_
  have h₃ := this (fun q => plus (cross q u)) (plus z) ?_
  have h₄ := this (fun q => minus (cross q u)) (minus z) ?_
  · exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) h₃)) h₄) |>.trans (by omega)
  all_goals intro a ha b hb he; simp only [plus, minus, cross] at he
  all_goals first
    | exact hc (hS ha) (hS hb) (Fin.ext (by omega)) | exact hr (hS ha) (hS hb) (Fin.ext (by omega))

private theorem clear_of_not_bad {n : ℕ} {S : Finset (Cell n)} {u q z : Cell n}
    (hq : q ∈ S) (h : q ∉ bad S u z) : Clear (cross u q) z ∧ Clear (cross q u) z := by
  simpa [bad, Clear, hq, not_or, and_assoc] using h

private theorem missing {n : ℕ} {B : Finset (Cell n)} (hB : B.card < n) (f : Cell n → Fin n) :
    ∃ i : Fin n, ∀ b ∈ B, i ≠ f b := by
  classical
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := B.image f) (t := univ)
    (by simpa using card_image_le.trans_lt hB)
  exact ⟨i, fun b hb he => hi (he ▸ mem_image_of_mem f hb)⟩

private def undo {n : ℕ} (C : Finset (Cell n)) (x y : Cell n) : Finset (Cell n) :=
  insert (cross y x) ((C.erase x).erase y)

-- Completing one hole spends at most nine absorbers of any other cell.
private theorem step {n k : ℕ} {B : Finset (Cell n)} (h : Eligible (k+1) B) :
    ∃ C x y, Eligible k C ∧ undo C x y = B := by
  classical
  obtain ⟨hcard, hB, ha⟩ := h
  have hlt : B.card < n := by omega
  obtain ⟨i, hi⟩ := missing hlt Prod.fst
  obtain ⟨j, hj⟩ := missing hlt Prod.snd
  obtain ⟨S, hSB, hSc, hSa⟩ := ha (i, j)
  obtain ⟨q, hq⟩ : S.Nonempty := card_pos.1 (by omega)
  have hqB := hSB hq
  obtain ⟨hxy, hdiag⟩ := hSa q hq
  let x := cross (i, j) q
  let y := cross q (i, j)
  have xy : Apart x y := ⟨hi q hqB, (hj q hqB).symm, hxy⟩
  have hyD : y ∉ B.erase q := fun hy => hj y (mem_of_mem_erase hy) rfl
  have hxD : x ∉ insert y (B.erase q) := by
    simp only [mem_insert, not_or]
    exact ⟨fun e => xy.1 (congrArg Prod.fst e), fun hx => hi x (mem_of_mem_erase hx) rfl⟩
  refine ⟨insert x (insert y (B.erase q)), x, y, ⟨?_, ?_, fun v => ?_⟩, ?_⟩
  · rw [card_insert_of_notMem hxD, card_insert_of_notMem hyD]
    have := card_erase_add_one hqB
    omega
  · refine good_insert (good_insert (fun a ha b hb => hB a (mem_of_mem_erase ha) b
      (mem_of_mem_erase hb)) fun b hb => ?_) fun b hb => ?_
    · have hbB := mem_of_mem_erase hb
      exact ⟨(hB q hqB b hbB (mem_erase.1 hb).1.symm).1, hj b hbB, (hdiag b hbB).2⟩
    rcases mem_insert.1 hb with rfl | hb
    · exact xy
    have hbB := mem_of_mem_erase hb
    exact ⟨hi b hbB, (hB q hqB b hbB (mem_erase.1 hb).1.symm).2.1, (hdiag b hbB).1⟩
  · obtain ⟨T, hTB, hTc, hTa⟩ := ha v
    have := (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_singleton q).le (bad_small hB hTB v x))) (bad_small hB hTB v y))
    have := card_le_card_sdiff_add_card (s := T) (t := {q} ∪ bad T v x ∪ bad T v y)
    refine ⟨T \ ({q} ∪ bad T v x ∪ bad T v y), fun r hr => ?_, by omega, fun r hr => ?_⟩
    all_goals simp only [mem_sdiff, mem_union, mem_singleton, not_or] at hr
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hr.2.1.1, hTB hr.1⟩))
    refine ⟨(hTa r hr.1).1, fun b hb => ?_⟩
    rcases mem_insert.1 hb with rfl | hb
    · exact clear_of_not_bad hr.1 hr.2.1.2
    rcases mem_insert.1 hb with rfl | hb
    · exact clear_of_not_bad hr.1 hr.2.2
    · exact (hTa r hr.1).2 b (mem_of_mem_erase hb)
  · show insert q _ = B
    rw [erase_insert hxD, erase_insert hyD, insert_erase hqB]

private noncomputable def layer (n k : ℕ) : Finset (Finset (Cell n)) := by
  classical
  exact univ.filter (Eligible k)

private theorem mem_layer {n k : ℕ} {B : Finset (Cell n)} :
    B ∈ layer n k ↔ Eligible k B := by
  classical
  simp [layer]

private theorem layer_bound (n k : ℕ) : (layer n k).card ≤ numQueens n * n^(4*k) := by
  classical
  induction k with
  | zero =>
    refine (card_le_card (t := (univ.filter (IsQueens (n := n))).image
      fun σ => univ.filter fun a : Cell n => σ a.1 = a.2) fun B hB => ?_).trans
      (card_image_le.trans (by simp [numQueens]))
    obtain ⟨hcard, hB, -⟩ := mem_layer.1 hB
    have he : Fintype.card B = Fintype.card (Fin n) := by simpa using hcard
    obtain ⟨hf, hg⟩ := coord_inj hB
    let e := Equiv.ofBijective (fun b : B => b.1.1) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h => Subtype.ext (hf a.2 b.2 h), he⟩)
    let σ := e.symm.trans (Equiv.ofBijective (fun b : B => b.1.2)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨fun a b h => Subtype.ext (hg a.2 b.2 h), he⟩))
    have graph (i : Fin n) : (i, σ i) ∈ B :=
      (Prod.ext (e.apply_symm_apply i) rfl : (e.symm i).1 = (i, σ i)) ▸ (e.symm i).2
    have app (i j : Fin n) (h : i ≠ j) :=
      hB _ (graph i) _ (graph j) fun hh => h (congrArg Prod.fst hh)
    refine mem_image.2 ⟨σ, mem_filter.2 ⟨mem_univ _, fun i j h => of_not_not fun hij =>
      (app i j hij).2.2.2 h, fun i j h => of_not_not fun hij => (app i j hij).2.2.1 h⟩, ?_⟩
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => by simpa only [h, Prod.mk.eta] using graph a.1,
      fun ha => congrArg Prod.snd (hf (e.symm a.1).2 ha (e.apply_symm_apply a.1))⟩
  | succ k ih =>
    refine (card_le_card (t := (layer n k ×ˢ (univ : Finset (Cell n × Cell n))).image
      fun p => undo p.1 p.2.1 p.2.2) fun B hB => ?_).trans (card_image_le.trans ?_)
    · obtain ⟨C, x, y, hC, rfl⟩ := step (mem_layer.1 hB)
      exact mem_image.2 ⟨(C, x, y), by simp [mem_layer.2 hC], rfl⟩
    simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ ih).trans_eq (by ring)

end QueensCompletion

open QueensCompletion in
theorem OMA.solution : OMA.R_Green97_green_97_variants_simkin_R3_H2_R1.H2 := by
  classical
  intro n k A
  dsimp only
  intro h
  exact (Finset.card_le_card (show A ⊆ layer n k from fun B hB => mem_layer.mpr (h B hB))).trans
    (layer_bound n k)
