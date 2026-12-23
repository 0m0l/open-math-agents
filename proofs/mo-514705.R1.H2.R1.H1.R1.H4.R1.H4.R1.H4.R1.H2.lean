import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Small-generator union-support elimination on ten, eleven, and twelve elements
(mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2).

* On Fin 10, if the union B of all three-element members of F has cardinality 5, then B is either
  the union of two three-element members meeting in one vertex or spans three three-element members
  sharing a two-vertex core; in both configurations uniform weights (3, 1) on B and univ \ B yield
  nonnegative fiberwise excess.
* On Fin 11, if the union B of all three- and four-element members of F has cardinality 5, assigning
  weights (4, 3, 1) on (T, B \ T, univ \ B) when a three-element member T lies in F and uniform
  weights (2, 1) when F has no three-element member yields nonnegative fiberwise excess.
* On Fin 12, if the union B of all three-, four-, and five-element members of F is nonempty and has
  cardinality at most 4, assigning weights (3, 1) when B.card = 3, weights (4, 2, 1) on
  (T, B \ T, univ \ B) when B.card = 4 with a three-element member T, and weights (2, 1) when
  B.card = 4 with no three-element member yields nonnegative fiberwise excess.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2

open Finset

private lemma biUnion_mem {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F) (hsub : G ⊆ F) (hne : G.Nonempty) :
    G.biUnion id ∈ F := by
  classical
  induction G using Finset.induction_on with
  | empty => simp at hne
  | @insert X G _ ih =>
    have hXF : X ∈ F := hsub (mem_insert_self X G)
    by_cases hGne : G.Nonempty
    · rw [biUnion_insert]
      exact huc X hXF (G.biUnion id) (ih (fun Y hY => hsub (mem_insert_of_mem hY)) hGne)
    · rw [not_nonempty_iff_eq_empty.mp hGne]
      simpa using hXF

private lemma incidence {m : ℕ} (F : Finset (Finset (Fin m))) (w : Fin m → ℕ) :
    (∑ A ∈ F, ∑ i ∈ A, w i) = ∑ i : Fin m, w i * (F.filter (i ∈ ·)).card := by
  calc
    _ = ∑ A ∈ F, ∑ i : Fin m, if i ∈ A then w i else 0 := by simp
    _ = ∑ i : Fin m, ∑ A ∈ F, if i ∈ A then w i else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [Nat.mul_comm]

private lemma witness {m : ℕ} (F : Finset (Finset (Fin m))) (w : Fin m → ℕ)
    (hwp : 0 < ∑ i : Fin m, w i)
    (hw : F.card * (∑ i : Fin m, w i) ≤ 2 * (∑ A ∈ F, ∑ i ∈ A, w i)) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  by_contra! hfail
  have hsum : ∑ i : Fin m, w i * (2 * (F.filter (i ∈ ·)).card + 1) ≤
      ∑ i : Fin m, w i * F.card :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i) (hfail i))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul] at hsum
  rw [incidence] at hw
  have htwice : (∑ i : Fin m, w i * (2 * (F.filter (i ∈ ·)).card)) =
      2 * (∑ i : Fin m, w i * (F.filter (i ∈ ·)).card) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [htwice, mul_comm (∑ i : Fin m, w i) F.card] at hsum
  omega

private lemma indexed_sum {α : Type} [Fintype α] [DecidableEq α] (D : Finset α) (I : List ℕ)
    (d : ℕ → α) (s : α → ℤ) (all : (I.map d).toFinset = univ) (nd : (I.map d).Nodup) :
    ∑ u ∈ D, s u = (I.map (fun i => s (d i) * (if d i ∈ D then (1 : ℤ) else 0))).sum := by
  have h : (univ.filter (· ∈ D) : Finset α) = D := by ext; simp
  calc
    _ = ∑ u : α, if u ∈ D then s u else 0 := by rw [← sum_filter, h]
    _ = ((I.map d).map (fun u => if u ∈ D then s u else 0)).sum := by
      rw [← List.sum_toFinset _ nd, all]
    _ = _ := by simp [List.map_map, Function.comp_def, mul_ite]

private lemma indicator_join {α : Type} [DecidableEq α] (D : Finset (Finset α))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (d : ℕ → Finset α) (du : ∀ i j, d (i ||| j) = d i ∪ d j) (i j : ℕ) :
    (if d i ∈ D then (1 : ℤ) else 0) + (if d j ∈ D then 1 else 0) -
      (if d (i ||| j) ∈ D then 1 else 0) ≤ 1 := by
  rw [du]
  by_cases a : d i ∈ D <;> by_cases b : d j ∈ D
  · simp [a, b, closed _ a _ b]
  all_goals split_ifs <;> omega

private lemma indicator_force {α : Type} [DecidableEq α] (D : Finset (Finset α))
    (d : ℕ → Finset α) (du : ∀ i j, d (i ||| j) = d i ∪ d j) {t : ℕ}
    (h : ∀ U ∈ D, U ∪ d t ∈ D) (i : ℕ) :
    (if d i ∈ D then (1 : ℤ) else 0) ≤ (if d (i ||| t) ∈ D then 1 else 0) := by
  rw [du]
  by_cases hi : d i ∈ D
  · simp [hi, h _ hi]
  · simp [hi]; split_ifs <;> omega

private lemma decode_union (b i j : ℕ) :
    (univ.filter (fun a : Fin b => (i ||| j).testBit a.val)) =
    (univ.filter (fun a : Fin b => i.testBit a.val)) ∪
    (univ.filter (fun a : Fin b => j.testBit a.val)) := by
  ext
  simp

private lemma weight_sum {V : Type} [DecidableEq V] (X B : Finset V) (a d : ℕ) :
    (∑ i ∈ X, if i ∈ B then a else d) = a * (X ∩ B).card + d * (X \ B).card := by
  have yes : X.filter (· ∈ B) = X ∩ B := by ext; simp
  have no : X.filter (· ∉ B) = X \ B := by ext; simp
  rw [sum_ite, yes, no]
  simp [mul_comm]

private lemma reassemble {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (B : Finset V) (f : Finset V → ℤ) (offset : ℤ)
    (bound : ∀ K ∈ (univ \ B).powerset,
       (if K = univ \ B then offset else 0) - (if K = ∅ then offset else 0) ≤
       ∑ X ∈ F.filter (fun X => X \ B = K), f X) : 0 ≤ ∑ X ∈ F, f X := by
  have h := sum_le_sum bound
  have maps (x : Finset V) (_ : x ∈ F) : x \ B ∈ (univ \ B).powerset := by
    apply mem_powerset.mpr
    exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
  rw [sum_fiberwise_of_maps_to maps, sum_sub_distrib] at h
  simpa using h

private lemma coordinates {V : Type} [DecidableEq V] (B : Finset V) {b : ℕ} (size : B.card = b) :
    ∃ e : Fin b ↪ V, univ.map e = B := by
  classical
  let h : Fin b ≃ B := Fintype.equivOfCardEq (by simpa using size.symm)
  let e := h.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  refine ⟨e, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hv
    exact (h i).2
  · intro hv
    exact mem_map.mpr ⟨h.symm ⟨v, hv⟩, mem_univ _, congrArg Subtype.val (h.apply_symm_apply _)⟩

private def appendEmb {V : Type} {a b : ℕ} (eA : Fin a ↪ V) (eB : Fin b ↪ V)
    (hdisj : ∀ i j, eA i ≠ eB j) : Fin (a + b) ↪ V where
  toFun k := if h : k.val < a then eA ⟨k.val, h⟩ else eB ⟨k.val - a, by omega⟩
  inj' := by
    intro k1 k2 heq
    dsimp only at heq
    by_cases h1 : k1.val < a <;> by_cases h2 : k2.val < a
    · rw [dif_pos h1, dif_pos h2] at heq
      exact Fin.ext (Fin.mk.inj (eA.injective heq))
    · rw [dif_pos h1, dif_neg h2] at heq
      exact (hdisj _ _ heq).elim
    · rw [dif_neg h1, dif_pos h2] at heq
      exact (hdisj _ _ heq.symm).elim
    · rw [dif_neg h1, dif_neg h2] at heq
      have hval : k1.val - a = k2.val - a := Fin.mk.inj (eB.injective heq)
      exact Fin.ext (by omega)

private lemma appendEmb_apply {V : Type} {a b : ℕ}
    (eA : Fin a ↪ V) (eB : Fin b ↪ V) (hdisj : ∀ i j, eA i ≠ eB j) (k : Fin (a + b)) :
    appendEmb eA eB hdisj k =
      if h : k.val < a then eA ⟨k.val, h⟩ else eB ⟨k.val - a, by omega⟩ := rfl

private lemma appendEmb_left {V : Type} [DecidableEq V] {a b : ℕ}
    (eA : Fin a ↪ V) (eB : Fin b ↪ V) (hdisj : ∀ i j, eA i ≠ eB j) :
    ((univ : Finset (Fin (a + b))).filter (fun k => k.val < a)).map (appendEmb eA eB hdisj) =
      univ.map eA := by
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k.val, hk⟩, ?_⟩
    rw [appendEmb_apply, dif_pos hk]
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i.val, by omega⟩, i.isLt, ?_⟩
    rw [appendEmb_apply, dif_pos i.isLt]

private lemma appendEmb_right {V : Type} [DecidableEq V] {a b : ℕ}
    (eA : Fin a ↪ V) (eB : Fin b ↪ V) (hdisj : ∀ i j, eA i ≠ eB j) :
    ((univ : Finset (Fin (a + b))).filter (fun k => a ≤ k.val)).map (appendEmb eA eB hdisj) =
      univ.map eB := by
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hnot : ¬ k.val < a := by omega
    refine ⟨⟨k.val - a, by omega⟩, ?_⟩
    rw [appendEmb_apply, dif_neg hnot]
  · rintro ⟨j, rfl⟩
    have hge : a ≤ a + j.val := by omega
    have hnot : ¬ (a + j.val < a) := by omega
    refine ⟨⟨a + j.val, by omega⟩, hge, ?_⟩
    rw [appendEmb_apply, dif_neg hnot]
    congr 1
    ext
    dsimp
    omega

private lemma appendEmb_univ {V : Type} [DecidableEq V] {a b : ℕ}
    (eA : Fin a ↪ V) (eB : Fin b ↪ V) (hdisj : ∀ i j, eA i ≠ eB j) :
    (univ : Finset (Fin (a + b))).map (appendEmb eA eB hdisj) = (univ.map eA) ∪ (univ.map eB) := by
  have hu : (univ : Finset (Fin (a + b))) =
      (univ.filter (fun k : Fin (a + b) => k.val < a)) ∪
      (univ.filter (fun k : Fin (a + b) => a ≤ k.val)) := by
    ext k
    simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
    omega
  rw [hu, map_union, appendEmb_left, appendEmb_right]

private lemma sub3_in_4_coords {m : ℕ} (S B : Finset (Fin m))
    (hSB : S ⊆ B) (hS3 : S.card = 3) (hB4 : B.card = 4) :
    ∃ e : Fin 4 ↪ Fin m,
      univ.map e = B ∧
      (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)).map e = S := by
  classical
  have hD1 : (B \ S).card = 1 := by rw [card_sdiff_of_subset hSB, hB4, hS3]
  obtain ⟨eS, heS⟩ := coordinates S hS3
  obtain ⟨eD, heD⟩ := coordinates (B \ S) hD1
  have hd : ∀ i j, eS i ≠ eD j := by
    intro i j heq
    have h1 : eS i ∈ S := heS ▸ mem_map_of_mem eS (mem_univ i)
    have h2 : eD j ∈ B \ S := heD ▸ mem_map_of_mem eD (mem_univ j)
    rw [heq] at h1
    exact (mem_sdiff.mp h2).2 h1
  let e : Fin 4 ↪ Fin m := appendEmb eS eD hd
  have h7eq : (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) =
      (univ.filter (fun k : Fin 4 => k.val < 3)) := by decide +kernel
  refine ⟨e, ?_, ?_⟩
  · change (univ : Finset (Fin (3 + 1))).map (appendEmb eS eD hd) = B
    rw [appendEmb_univ, heS, heD, union_sdiff_of_subset hSB]
  · rw [h7eq]
    change ((univ : Finset (Fin (3 + 1))).filter (fun k => k.val < 3)).map (appendEmb eS eD hd) = S
    rw [appendEmb_left, heS]

private lemma sub3_in_5_coords {m : ℕ} (S B : Finset (Fin m))
    (hSB : S ⊆ B) (hS3 : S.card = 3) (hB5 : B.card = 5) :
    ∃ e : Fin 5 ↪ Fin m,
      univ.map e = B ∧
      (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).map e = S := by
  classical
  have hD2 : (B \ S).card = 2 := by rw [card_sdiff_of_subset hSB, hB5, hS3]
  obtain ⟨eS, heS⟩ := coordinates S hS3
  obtain ⟨eD, heD⟩ := coordinates (B \ S) hD2
  have hd : ∀ i j, eS i ≠ eD j := by
    intro i j heq
    have h1 : eS i ∈ S := heS ▸ mem_map_of_mem eS (mem_univ i)
    have h2 : eD j ∈ B \ S := heD ▸ mem_map_of_mem eD (mem_univ j)
    rw [heq] at h1
    exact (mem_sdiff.mp h2).2 h1
  let e : Fin 5 ↪ Fin m := appendEmb eS eD hd
  have h7eq : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) =
      (univ.filter (fun k : Fin 5 => k.val < 3)) := by decide +kernel
  refine ⟨e, ?_, ?_⟩
  · change (univ : Finset (Fin (3 + 2))).map (appendEmb eS eD hd) = B
    rw [appendEmb_univ, heS, heD, union_sdiff_of_subset hSB]
  · rw [h7eq]
    change ((univ : Finset (Fin (3 + 2))).filter (fun k => k.val < 3)).map (appendEmb eS eD hd) = S
    rw [appendEmb_left, heS]

private lemma sub4_in_5_coords {m : ℕ} (S B : Finset (Fin m))
    (hSB : S ⊆ B) (hS4 : S.card = 4) (hB5 : B.card = 5) :
    ∃ e : Fin 5 ↪ Fin m,
      univ.map e = B ∧
      (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)).map e = S := by
  classical
  have hD1 : (B \ S).card = 1 := by rw [card_sdiff_of_subset hSB, hB5, hS4]
  obtain ⟨eS, heS⟩ := coordinates S hS4
  obtain ⟨eD, heD⟩ := coordinates (B \ S) hD1
  have hd : ∀ i j, eS i ≠ eD j := by
    intro i j heq
    have h1 : eS i ∈ S := heS ▸ mem_map_of_mem eS (mem_univ i)
    have h2 : eD j ∈ B \ S := heD ▸ mem_map_of_mem eD (mem_univ j)
    rw [heq] at h1
    exact (mem_sdiff.mp h2).2 h1
  let e : Fin 5 ↪ Fin m := appendEmb eS eD hd
  have h15eq : (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) =
      (univ.filter (fun k : Fin 5 => k.val < 4)) := by decide +kernel
  refine ⟨e, ?_, ?_⟩
  · change (univ : Finset (Fin (4 + 1))).map (appendEmb eS eD hd) = B
    rw [appendEmb_univ, heS, heD, union_sdiff_of_subset hSB]
  · rw [h15eq]
    change ((univ : Finset (Fin (4 + 1))).filter (fun k => k.val < 4)).map (appendEmb eS eD hd) = S
    rw [appendEmb_left, heS]

private lemma pair3_meet1_in_5_coords {m : ℕ} (S₁ S₂ B : Finset (Fin m))
    (hS₁B : S₁ ⊆ B) (hS₂B : S₂ ⊆ B) (hS₁3 : S₁.card = 3) (hS₂3 : S₂.card = 3)
    (hB5 : B.card = 5) (hinter1 : (S₁ ∩ S₂).card = 1) :
    ∃ e : Fin 5 ↪ Fin m,
      univ.map e = B ∧
      (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).map e = S₁ ∧
      (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val)).map e = S₂ := by
  classical
  let I := S₁ ∩ S₂
  let D₁ := S₁ \ I
  let D₂ := S₂ \ I
  have hI1 : I.card = 1 := hinter1
  have hD₁2 : D₁.card = 2 := by
    dsimp [D₁]
    rw [card_sdiff_of_subset inter_subset_left, hS₁3, hI1]
  have hD₂2 : D₂.card = 2 := by
    dsimp [D₂]
    rw [card_sdiff_of_subset inter_subset_right, hS₂3, hI1]
  obtain ⟨eI, heI⟩ := coordinates I hI1
  obtain ⟨e1, he1⟩ := coordinates D₁ hD₁2
  obtain ⟨e2, he2⟩ := coordinates D₂ hD₂2
  have hd01 : ∀ i j, eI i ≠ e1 j := by
    intro i j heq
    have h1 : eI i ∈ I := heI ▸ mem_map_of_mem eI (mem_univ i)
    have h2 : e1 j ∈ D₁ := he1 ▸ mem_map_of_mem e1 (mem_univ j)
    rw [heq] at h1
    exact (mem_sdiff.mp h2).2 h1
  let e01 : Fin 3 ↪ Fin m := appendEmb eI e1 hd01
  have he01_univ : (univ : Finset (Fin 3)).map e01 = S₁ := by
    change (univ : Finset (Fin (1 + 2))).map (appendEmb eI e1 hd01) = S₁
    rw [appendEmb_univ, heI, he1, union_sdiff_of_subset inter_subset_left]
  have hd01_2 : ∀ i j, e01 i ≠ e2 j := by
    intro i j heq
    have h1 : e01 i ∈ S₁ := he01_univ ▸ mem_map_of_mem e01 (mem_univ i)
    have h2 : e2 j ∈ D₂ := he2 ▸ mem_map_of_mem e2 (mem_univ j)
    rw [heq] at h1
    obtain ⟨hS₂m, hnotI⟩ := mem_sdiff.mp h2
    exact hnotI (mem_inter.mpr ⟨h1, hS₂m⟩)
  let e : Fin 5 ↪ Fin m := appendEmb e01 e2 hd01_2
  have hunionB : S₁ ∪ S₂ = B := by
    apply eq_of_subset_of_card_le (union_subset hS₁B hS₂B)
    have hcu := card_union_add_card_inter S₁ S₂
    omega
  have hS₁D₂ : S₁ ∪ D₂ = B := by
    rw [← hunionB]
    ext x
    simp only [D₂, I, mem_union, mem_sdiff, mem_inter]
    tauto
  have h7eq : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) =
      (univ.filter (fun k : Fin 5 => k.val < 3)) := by decide +kernel
  have h25_split : (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val)) =
      ((univ.filter (fun k : Fin 5 => k.val < 3)).filter (fun k => k.val < 1)) ∪
      (univ.filter (fun k : Fin 5 => 3 ≤ k.val)) := by decide +kernel
  refine ⟨e, ?_, ?_, ?_⟩
  · change (univ : Finset (Fin (3 + 2))).map (appendEmb e01 e2 hd01_2) = B
    rw [appendEmb_univ, he01_univ, he2, hS₁D₂]
  · rw [h7eq]
    change ((univ : Finset (Fin (3 + 2))).filter (fun k => k.val < 3)).map
      (appendEmb e01 e2 hd01_2) = S₁
    rw [appendEmb_left, he01_univ]
  · rw [h25_split, map_union]
    have hright : ((univ : Finset (Fin (3 + 2))).filter (fun k => 3 ≤ k.val)).map
        (appendEmb e01 e2 hd01_2) = D₂ := by
      rw [appendEmb_right, he2]
    have hleft : (((univ : Finset (Fin 5)).filter (fun k => k.val < 3)).filter
        (fun k => k.val < 1)).map e = I := by
      have h0_5 : (((univ : Finset (Fin 5)).filter (fun k => k.val < 3)).filter
          (fun k => k.val < 1)) = {⟨0, by decide⟩} := by decide +kernel
      have h0_1 : (univ : Finset (Fin 1)) = {⟨0, by decide⟩} := by decide +kernel
      have he0 : e ⟨0, by decide⟩ = eI ⟨0, by decide⟩ := by
        change appendEmb e01 e2 hd01_2 ⟨0, by decide⟩ = eI ⟨0, by decide⟩
        rw [appendEmb_apply, dif_pos (by decide)]
        change appendEmb eI e1 hd01 ⟨0, by decide⟩ = eI ⟨0, by decide⟩
        rw [appendEmb_apply, dif_pos (by decide)]
      rw [h0_5, map_singleton, he0, ← heI, h0_1, map_singleton]
    rw [hleft, hright, union_sdiff_of_subset inter_subset_right]

private lemma sunflower3_in_5_coords {m : ℕ} (C B : Finset (Fin m)) (u v y : Fin m)
    (hC2 : C.card = 2) (huC : u ∉ C) (hvC : v ∉ C) (hyC : y ∉ C)
    (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y)
    (hCB : C ⊆ B) (huB : u ∈ B) (hvB : v ∈ B) (hyB : y ∈ B) (hB5 : B.card = 5) :
    ∃ e : Fin 5 ↪ Fin m,
      univ.map e = B ∧
      (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).map e = insert u C ∧
      (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)).map e = insert v C ∧
      (univ.filter (fun a : Fin 5 => (19 : ℕ).testBit a.val)).map e = insert y C := by
  classical
  obtain ⟨eC, heC⟩ := coordinates C hC2
  let eT : Fin 3 ↪ Fin m :=
    ⟨fun k => if k.val = 0 then u else if k.val = 1 then v else y, by
      intro a b h
      fin_cases a <;> fin_cases b <;> dsimp at h <;> try rfl
      all_goals exfalso; first | exact huv h | exact huv h.symm | exact huy h | exact huy h.symm | exact hvy h | exact hvy h.symm⟩
  have heT_univ : (univ : Finset (Fin 3)).map eT = {u, v, y} := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [eT]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [eT]⟩
      · exact ⟨1, by simp [eT]⟩
      · exact ⟨2, by simp [eT]⟩
  have hd : ∀ i j, eC i ≠ eT j := by
    intro i j heq
    have h1 : eC i ∈ C := heC ▸ mem_map_of_mem eC (mem_univ i)
    rw [heq] at h1
    fin_cases j <;> dsimp [eT] at h1
    · exact huC h1
    · exact hvC h1
    · exact hyC h1
  let e : Fin 5 ↪ Fin m := appendEmb eC eT hd
  have hT3 : ({u, v, y} : Finset (Fin m)).card = 3 := by
    rw [card_insert_of_notMem (by simp [huv, huy]),
      card_insert_of_notMem (by simp [hvy]), card_singleton]
  have hdisjCT : Disjoint C {u, v, y} := by
    rw [disjoint_right]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hunionB : C ∪ {u, v, y} = B := by
    apply eq_of_subset_of_card_le
    · refine union_subset hCB ?_
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [card_union_of_disjoint hdisjCT, hC2, hT3, hB5]
  have hleftC : ((univ : Finset (Fin 5)).filter (fun k => k.val < 2)).map e = C := by
    change ((univ : Finset (Fin (2 + 3))).filter (fun k => k.val < 2)).map
      (appendEmb eC eT hd) = C
    rw [appendEmb_left, heC]
  have he2 : e ⟨2, by decide⟩ = u := by
    change appendEmb eC eT hd ⟨2, by decide⟩ = u
    rw [appendEmb_apply, dif_neg (by decide)]
    rfl
  have he3 : e ⟨3, by decide⟩ = v := by
    change appendEmb eC eT hd ⟨3, by decide⟩ = v
    rw [appendEmb_apply, dif_neg (by decide)]
    rfl
  have he4 : e ⟨4, by decide⟩ = y := by
    change appendEmb eC eT hd ⟨4, by decide⟩ = y
    rw [appendEmb_apply, dif_neg (by decide)]
    rfl
  have h7 : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) =
      insert (⟨2, by decide⟩ : Fin 5) ((univ : Finset (Fin 5)).filter (fun k => k.val < 2)) := by
    decide +kernel
  have h11 : (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) =
      insert (⟨3, by decide⟩ : Fin 5) ((univ : Finset (Fin 5)).filter (fun k => k.val < 2)) := by
    decide +kernel
  have h19 : (univ.filter (fun a : Fin 5 => (19 : ℕ).testBit a.val)) =
      insert (⟨4, by decide⟩ : Fin 5) ((univ : Finset (Fin 5)).filter (fun k => k.val < 2)) := by
    decide +kernel
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · change (univ : Finset (Fin (2 + 3))).map (appendEmb eC eT hd) = B
    rw [appendEmb_univ, heC, heT_univ, hunionB]
  · rw [h7, map_insert, hleftC, he2]
  · rw [h11, map_insert, hleftC, he3]
  · rw [h19, map_insert, hleftC, he4]

private lemma nonempty_full {c : ℕ} (D : Finset (Finset (Fin c))) (hne : D.Nonempty)
    (stable : ∀ U ∈ D, U ∪ univ ∈ D) : univ ∈ D := by
  obtain ⟨U, hu⟩ := hne
  simpa only [union_eq_right.mpr (subset_univ U)] using stable U hu

private lemma slice_support_gen {m c min0 outMin : ℕ} (F : Finset (Finset (Fin m)))
    (e : Fin c ↪ Fin m) (K : Finset (Fin m))
    (closed : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (empty : ∅ ∈ F) (fullSet : univ ∈ F)
    (minSize : ∀ X ∈ F, X.Nonempty → min0 ≤ X.card)
    (outSize : ∀ X ∈ F, ¬ X ⊆ univ.map e → outMin ≤ X.card)
    (hK : K ⊆ univ \ (univ.map e)) :
    let B := univ.map e
    let X (U : Finset (Fin c)) := K ∪ U.map e
    let D := univ.filter fun U => X U ∈ F
    (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) ∧ (K = ∅ → ∅ ∈ D) ∧ (K = univ \ B → univ ∈ D) ∧
    (K.card = 0 → ∀ U ∈ D, U.card = 0 ∨ min0 ≤ U.card) ∧
    (0 < K.card → ∀ U ∈ D, outMin ≤ K.card + U.card) ∧
    (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) ∧
    (∀ s : Finset (Fin m) → ℤ,
      (∑ Y ∈ F.filter (fun Y => Y \ B = K), s Y) = ∑ U ∈ D, s (X U)) := by
  classical
  let B := (univ : Finset (Fin c)).map e
  let X (U : Finset (Fin c)) := K ∪ U.map e
  let D := (univ : Finset (Finset (Fin c))).filter fun U => X U ∈ F
  have mem (U) : U ∈ D ↔ X U ∈ F := by simp [D]
  have inner (U : Finset (Fin c)) : U.map e ⊆ B := map_subset_map.mpr (subset_univ _)
  have dis : Disjoint K B := by
    apply disjoint_left.mpr
    intro i hi hb
    exact (mem_sdiff.mp (hK hi)).2 hb
  have ins (U) : X U ∩ B = U.map e := by
    ext i
    simp only [X, mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, hb⟩
      · exact (disjoint_left.mp dis h hb).elim
      · exact h
    · exact fun h => ⟨Or.inr h, inner U h⟩
  have out (U) : X U \ B = K := by
    ext i
    simp only [X, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hb⟩
      · exact h
      · exact (hb (inner U h)).elim
    · exact fun h => ⟨Or.inl h, disjoint_left.mp dis h⟩
  have cardX (U) : (X U).card = K.card + U.card := by
    change (K ∪ U.map e).card = _
    rw [card_union_of_disjoint (dis.mono_right (inner U)), card_map]
  have inject : Function.Injective X := by
    intro U V eq
    exact Finset.map_injective e <| (ins U).symm.trans ((congrArg (· ∩ B) eq).trans (ins V))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hu V hv
    apply (mem _).mpr
    have := closed (X U) ((mem U).mp hu) (X V) ((mem V).mp hv)
    simpa [X, map_union, union_assoc, union_left_comm, union_comm] using this
  · intro z
    apply (mem _).mpr
    simpa [X, z] using empty
  · intro z
    apply (mem _).mpr
    have eq : X univ = univ := by ext i; simp [X, z]
    rwa [eq]
  · intro hk0 U hu
    by_cases h : (X U).Nonempty
    · have hc := minSize _ ((mem _).mp hu) h
      rw [cardX U, hk0, zero_add] at hc
      exact Or.inr hc
    · have z : X U = ∅ := not_nonempty_iff_eq_empty.mp h
      have hc : (X U).card = 0 := by simp [z]
      rw [cardX U, hk0, zero_add] at hc
      exact Or.inl hc
  · intro hkp U hu
    obtain ⟨x, hxK⟩ := card_pos.mp hkp
    have hnotSub : ¬ X U ⊆ B := by
      intro hsub
      exact (mem_sdiff.mp (hK hxK)).2 (hsub (mem_union_left _ hxK))
    exact (cardX U) ▸ outSize (X U) ((mem U).mp hu) hnotSub
  · intro H hH U hu
    apply (mem _).mpr
    have := closed _ ((mem _).mp hu) _ hH
    simpa [X, map_union, union_assoc] using this
  · intro score
    have eq : D.image X = F.filter (fun Y => Y \ B = K) := by
      ext Y
      constructor
      · rintro hy
        obtain ⟨U, hu, rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨(mem _).mp hu, out U⟩
      · intro hy
        obtain ⟨hf, base⟩ := mem_filter.mp hy
        let U := univ.filter (fun i : Fin c => e i ∈ Y)
        have val : X U = Y := by
          ext a
          simp only [X, mem_union]
          by_cases h : a ∈ B
          · obtain ⟨i, _, rfl⟩ := mem_map.mp h
            have nk : e i ∉ K := fun hm =>
              disjoint_left.mp dis hm (inner univ (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
            simp [U, nk]
          · have : a ∈ K ↔ a ∈ Y := by rw [← base]; simp [h]
            have hn : a ∉ U.map e := fun hu => h (inner U hu)
            simp [hn, this]
        exact mem_image.mpr ⟨U, (mem _).mpr (val ▸ hf), val⟩
    rw [← eq, sum_image (fun _ _ _ _ eq => inject eq)]


private lemma m10_b5_case1_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force25 : ∀ i, v i ≤ v (i ||| 25))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,25,31] : List ℕ), v i = 1) :
    (-14 : ℤ) ≤ (-20 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (10 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow13 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow14 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow15 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow16 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow17 : -v 25 ≤ -1 := neg_le_neg (_fixed 25 (by decide +kernel)).ge
  have hrow19 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow20 : v 7 + v 13 - v 15 ≤ 1 := _join 7 13
  have hrow21 : v 7 + v 14 - v 15 ≤ 1 := _join 7 14
  have hrow22 : v 7 + v 19 - v 23 ≤ 1 := _join 7 19
  have hrow23 : v 7 + v 22 - v 23 ≤ 1 := _join 7 22
  have hrow24 : v 11 + v 25 - v 27 ≤ 1 := _join 11 25
  have hrow25 : v 21 + v 25 - v 29 ≤ 1 := _join 21 25
  have hrow26 : v 25 + v 26 - v 27 ≤ 1 := _join 25 26
  have hrow27 : v 25 + v 28 - v 29 ≤ 1 := _join 25 28
  by_contra! hfail
  have bad : (-20 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (10 : ℤ) * v 31 ≤ (-15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 20 * (high 0) + 14 * hrow1 + 14 * hrow2 + 8 * hrow3 + 14 * hrow4 + 8 * hrow5 + 8 * hrow6 + 6 * hrow7 + 14 * hrow8 + 8 * hrow9 + 8 * hrow10 + 8 * hrow11 + 14 * hrow12 + 8 * hrow13 + 8 * hrow14 + 8 * hrow15 + 8 * hrow16 + 6 * hrow17 + 4 * (low 30) + 10 * hrow19 + 2 * hrow20 + 2 * hrow21 + 2 * hrow22 + 2 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * hrow27
  omega

private lemma m10_b5_case1_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force25 : ∀ i, v i ≤ v (i ||| 25))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (6 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow9 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow10 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow13 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow14 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow15 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow17 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow21 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (6 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 18 * hrow0 + 12 * hrow1 + 12 * hrow2 + 6 * hrow3 + 12 * hrow4 + 6 * hrow5 + 6 * hrow6 + 12 * hrow7 + 6 * hrow8 + 6 * hrow9 + 6 * hrow10 + 6 * (low 15) + 12 * hrow12 + 6 * hrow13 + 6 * hrow14 + 6 * hrow15 + 6 * (low 23) + 6 * hrow17 + 6 * (low 27) + 6 * (low 29) + 6 * (low 30) + 12 * hrow21
  omega

private lemma m10_b5_case1_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force25 : ∀ i, v i ≤ v (i ||| 25))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow4 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow15 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow16 : v 6 + v 24 - v 30 ≤ 1 := _join 6 24
  have hrow17 : v 6 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 6)
  have hrow18 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 9)
  have hrow19 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 10)
  have hrow20 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow21 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  have hrow22 : v 3 - v 27 ≤ 0 := sub_nonpos.mpr (_force25 3)
  have hrow23 : v 5 - v 29 ≤ 0 := sub_nonpos.mpr (_force25 5)
  have hrow24 : v 12 - v 29 ≤ 0 := sub_nonpos.mpr (_force25 12)
  have hrow25 : v 18 - v 27 ≤ 0 := sub_nonpos.mpr (_force25 18)
  have hrow26 : v 24 - v 25 ≤ 0 := sub_nonpos.mpr (_force25 24)
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 10 * hrow1 + 10 * hrow2 + 10 * hrow3 + 10 * hrow4 + 2 * (low 11) + 2 * (low 13) + 2 * (low 14) + 10 * hrow8 + 2 * (low 19) + 2 * (low 21) + 2 * (low 22) + 2 * (low 26) + 2 * (low 28) + 6 * (low 30) + 14 * hrow15 + 2 * hrow16 + 2 * hrow17 + 4 * hrow18 + 4 * hrow19 + 4 * hrow20 + 4 * hrow21 + 4 * hrow22 + 4 * hrow23 + 4 * hrow24 + 4 * hrow25 + 2 * hrow26
  omega

private lemma m10_b5_case1_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force25 : ∀ i, v i ≤ v (i ||| 25))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (10 : ℤ) * v 27 + (4 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow10 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow11 : v 1 + v 18 - v 19 ≤ 1 := _join 1 18
  have hrow12 : v 2 + v 24 - v 26 ≤ 1 := _join 2 24
  have hrow13 : v 4 + v 9 - v 13 ≤ 1 := _join 4 9
  have hrow14 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow15 : v 6 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 6)
  have hrow16 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow17 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 12)
  have hrow18 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow19 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow20 : v 1 - v 25 ≤ 0 := sub_nonpos.mpr (_force25 1)
  have hrow21 : v 2 - v 27 ≤ 0 := sub_nonpos.mpr (_force25 2)
  have hrow22 : v 3 - v 27 ≤ 0 := sub_nonpos.mpr (_force25 3)
  have hrow23 : v 4 - v 29 ≤ 0 := sub_nonpos.mpr (_force25 4)
  have hrow24 : v 5 - v 29 ≤ 0 := sub_nonpos.mpr (_force25 5)
  have hrow25 : v 10 - v 27 ≤ 0 := sub_nonpos.mpr (_force25 10)
  have hrow26 : v 20 - v 29 ≤ 0 := sub_nonpos.mpr (_force25 20)
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (10 : ℤ) * v 27 + (4 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 4 * (low 11) + 2 * (low 13) + 4 * (low 14) + 2 * (low 19) + 4 * (low 21) + 4 * (low 22) + 2 * (low 26) + 4 * (low 28) + 10 * (low 30) + 16 * hrow10 + 2 * hrow11 + 2 * hrow12 + 2 * hrow13 + 2 * hrow14 + 2 * hrow15 + 8 * hrow16 + 2 * hrow17 + 8 * hrow18 + 2 * hrow19 + 4 * hrow20 + 6 * hrow21 + 2 * hrow22 + 6 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26
  omega

private lemma m10_b5_case1_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force25 : ∀ i, v i ≤ v (i ||| 25))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (6 : ℤ) * v 19 + (0 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (12 : ℤ) * v 23 + (0 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (12 : ℤ) * v 27 + (6 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (18 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow13 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow14 : v 1 + v 10 - v 11 ≤ 1 := _join 1 10
  have hrow15 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow16 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow17 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow18 : v 0 - v 25 ≤ 0 := sub_nonpos.mpr (_force25 0)
  have hrow19 : v 2 - v 27 ≤ 0 := sub_nonpos.mpr (_force25 2)
  have hrow20 : v 4 - v 29 ≤ 0 := sub_nonpos.mpr (_force25 4)
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (6 : ℤ) * v 19 + (0 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (12 : ℤ) * v 23 + (0 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (12 : ℤ) * v 27 + (6 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (18 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 6 * (low 10) + 6 * (low 13) + 6 * (low 14) + 6 * (low 15) + 6 * (low 19) + 6 * (low 21) + 6 * (low 22) + 6 * (low 23) + 6 * (low 26) + 6 * (low 27) + 6 * (low 28) + 6 * (low 29) + 12 * (low 30) + 18 * hrow13 + 6 * hrow14 + 6 * hrow15 + 6 * hrow16 + 6 * hrow17 + 6 * hrow18 + 6 * hrow19 + 6 * hrow20
  omega

private lemma m10_b5_case1_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force25 : ∀ i, v i ≤ v (i ||| 25))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (14 : ℤ) ≤ (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (14 : ℤ) * v 23 + (2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (14 : ℤ) * v 27 + (8 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (20 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow23 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow24 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow25 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow26 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow27 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow28 : v 0 - v 25 ≤ 0 := sub_nonpos.mpr (_force25 0)
  have hrow29 : v 2 - v 27 ≤ 0 := sub_nonpos.mpr (_force25 2)
  have hrow30 : v 4 - v 29 ≤ 0 := sub_nonpos.mpr (_force25 4)
  have hrow31 : v 8 - v 25 ≤ 0 := sub_nonpos.mpr (_force25 8)
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (14 : ℤ) * v 23 + (2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (14 : ℤ) * v 27 + (8 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (20 : ℤ) * v 31 ≤ (13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 2 * (low 3) + 2 * (low 5) + 2 * (low 6) + 2 * (low 9) + 2 * (low 10) + 8 * (low 11) + 2 * (low 12) + 8 * (low 13) + 8 * (low 14) + 12 * (low 15) + 2 * (low 17) + 2 * (low 18) + 8 * (low 19) + 2 * (low 20) + 8 * (low 21) + 8 * (low 22) + 10 * (low 23) + 2 * (low 24) + 8 * (low 26) + 10 * (low 27) + 8 * (low 28) + 10 * (low 29) + 14 * (low 30) + 20 * hrow23 + 4 * hrow24 + 4 * hrow25 + 2 * hrow26 + 4 * hrow27 + 6 * hrow28 + 4 * hrow29 + 4 * hrow30 + 2 * hrow31
  omega

private lemma fiber_m10_b5_case1 (k : ℕ) (hk : k ≤ 5) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen25 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 4 ≤ k + U.card) :
    (if k = 0 then -14 else if k = 5 then 14 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 20) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have h7D : k = 0 → d 7 ∈ D := by
    intro hk0
    simpa [d] using gen7 ∅ (zero hk0)
  have force25 : ∀ i, v i ≤ v (i ||| 25) := indicator_force D d du gen25
  have h25D : k = 0 → d 25 ∈ D := by
    intro hk0
    simpa [d] using gen25 ∅ (zero hk0)
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 25)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hrest⟩
      · exact hi ▸ full
      · rcases hrest with hi0 | hih1 | hih2
        · exact hi0 ▸ zero hk0
        · exact hih1 ▸ h7D hk0
        · exact hih2 ▸ h25D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 20) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (6 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 20) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,25,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 25)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m10_b5_case1_layer_0 v bit join force7 force25 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-14 : ℤ) ≤ ((-20 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((-2 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((4 : ℤ) * v 15 + ((-14 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((4 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((10 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 25)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 1 + (d i).card < 4 := by decide +kernel
    have cert := m10_b5_case1_layer_1 v bit join force7 force25 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 25)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 2 + (d i).card < 4 := by decide +kernel
    have cert := m10_b5_case1_layer_2 v bit join force7 force25 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 25)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 3 + (d i).card < 4 := by decide +kernel
    have cert := m10_b5_case1_layer_3 v bit join force7 force25 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 25)) := by decide +kernel
    have cert := m10_b5_case1_layer_4 v bit join force7 force25 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((0 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((18 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 25)) := by decide +kernel
    have cert := m10_b5_case1_layer_5 v bit join force7 force25 (fun i hi => stable i (hfx i hi))
    change (14 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((14 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((14 : ℤ) * v 23 + ((2 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((14 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((14 : ℤ) * v 29 + ((14 : ℤ) * v 30 + ((20 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m10_b5_case2_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force11 : ∀ i, v i ≤ v (i ||| 11))
    (_force19 : ∀ i, v i ≤ v (i ||| 19))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,11,19,31] : List ℕ), v i = 1) :
    (-14 : ℤ) ≤ (-20 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (10 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : -v 11 ≤ -1 := neg_le_neg (_fixed 11 (by decide +kernel)).ge
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow14 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow15 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow17 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow18 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow20 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow21 : v 13 + v 25 - v 29 ≤ 1 := _join 13 25
  have hrow22 : v 14 + v 22 - v 30 ≤ 1 := _join 14 22
  have hrow23 : v 14 + v 26 - v 30 ≤ 1 := _join 14 26
  have hrow24 : v 21 + v 28 - v 29 ≤ 1 := _join 21 28
  have hrow25 : v 22 + v 26 - v 30 ≤ 1 := _join 22 26
  have hrow26 : v 7 - v 15 ≤ 0 := sub_nonpos.mpr (_force11 7)
  have hrow27 : v 7 - v 23 ≤ 0 := sub_nonpos.mpr (_force19 7)
  have hrow28 : v 11 - v 27 ≤ 0 := sub_nonpos.mpr (_force19 11)
  by_contra! hfail
  have bad : (-20 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (10 : ℤ) * v 31 ≤ (-15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-4 : ℤ) := by
    linear_combination bad + 20 * (high 0) + 14 * hrow1 + 14 * hrow2 + 8 * hrow3 + 14 * hrow4 + 8 * hrow5 + 8 * hrow6 + 6 * hrow7 + 14 * hrow8 + 8 * hrow9 + 8 * hrow10 + 2 * hrow11 + 8 * hrow12 + 14 * hrow13 + 8 * hrow14 + 8 * hrow15 + 2 * (high 19) + 8 * hrow17 + 8 * hrow18 + (low 30) + 10 * hrow20 + 2 * hrow21 + hrow22 + hrow23 + 2 * hrow24 + hrow25 + 4 * hrow26 + 4 * hrow27 + 4 * hrow28
  omega

private lemma m10_b5_case2_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force11 : ∀ i, v i ≤ v (i ||| 11))
    (_force19 : ∀ i, v i ≤ v (i ||| 19))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (6 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow9 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow10 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow13 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow14 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow15 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow17 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow21 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (6 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 18 * hrow0 + 12 * hrow1 + 12 * hrow2 + 6 * hrow3 + 12 * hrow4 + 6 * hrow5 + 6 * hrow6 + 12 * hrow7 + 6 * hrow8 + 6 * hrow9 + 6 * hrow10 + 6 * (low 15) + 12 * hrow12 + 6 * hrow13 + 6 * hrow14 + 6 * hrow15 + 6 * (low 23) + 6 * hrow17 + 6 * (low 27) + 6 * (low 29) + 6 * (low 30) + 12 * hrow21
  omega

private lemma m10_b5_case2_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force11 : ∀ i, v i ≤ v (i ||| 11))
    (_force19 : ∀ i, v i ≤ v (i ||| 19))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow4 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow7 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow13 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow14 : v 5 + v 17 - v 21 ≤ 1 := _join 5 17
  have hrow15 : v 9 + v 24 - v 25 ≤ 1 := _join 9 24
  have hrow16 : v 18 + v 20 - v 22 ≤ 1 := _join 18 20
  have hrow17 : v 5 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 5)
  have hrow18 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 12)
  have hrow19 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow20 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow21 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  have hrow22 : v 3 - v 11 ≤ 0 := sub_nonpos.mpr (_force11 3)
  have hrow23 : v 6 - v 15 ≤ 0 := sub_nonpos.mpr (_force11 6)
  have hrow24 : v 24 - v 27 ≤ 0 := sub_nonpos.mpr (_force11 24)
  have hrow25 : v 3 - v 19 ≤ 0 := sub_nonpos.mpr (_force19 3)
  have hrow26 : v 9 - v 27 ≤ 0 := sub_nonpos.mpr (_force19 9)
  have hrow27 : v 10 - v 27 ≤ 0 := sub_nonpos.mpr (_force19 10)
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 10 * hrow1 + 10 * hrow2 + 10 * hrow3 + 10 * hrow4 + 2 * (low 13) + 2 * (low 14) + 10 * hrow7 + (low 22) + 2 * (low 26) + 2 * (low 28) + 8 * (low 29) + 8 * (low 30) + 14 * hrow13 + 2 * hrow14 + 2 * hrow15 + hrow16 + 2 * hrow17 + 4 * hrow18 + 2 * hrow19 + 3 * hrow20 + 3 * hrow21 + 2 * hrow22 + 4 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 4 * hrow27
  omega

private lemma m10_b5_case2_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force11 : ∀ i, v i ≤ v (i ||| 11))
    (_force19 : ∀ i, v i ≤ v (i ||| 19))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (10 : ℤ) * v 27 + (4 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow10 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow11 : v 1 + v 12 - v 13 ≤ 1 := _join 1 12
  have hrow12 : v 2 + v 20 - v 22 ≤ 1 := _join 2 20
  have hrow13 : v 2 + v 24 - v 26 ≤ 1 := _join 2 24
  have hrow14 : v 5 + v 16 - v 21 ≤ 1 := _join 5 16
  have hrow15 : v 8 + v 17 - v 25 ≤ 1 := _join 8 17
  have hrow16 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow17 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 10)
  have hrow18 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow19 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow20 : v 2 - v 11 ≤ 0 := sub_nonpos.mpr (_force11 2)
  have hrow21 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (_force11 4)
  have hrow22 : v 17 - v 27 ≤ 0 := sub_nonpos.mpr (_force11 17)
  have hrow23 : v 1 - v 19 ≤ 0 := sub_nonpos.mpr (_force19 1)
  have hrow24 : v 3 - v 19 ≤ 0 := sub_nonpos.mpr (_force19 3)
  have hrow25 : v 6 - v 23 ≤ 0 := sub_nonpos.mpr (_force19 6)
  have hrow26 : v 8 - v 27 ≤ 0 := sub_nonpos.mpr (_force19 8)
  have hrow27 : v 9 - v 27 ≤ 0 := sub_nonpos.mpr (_force19 9)
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (10 : ℤ) * v 27 + (4 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-8 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 2 * (low 13) + 4 * (low 14) + 2 * (low 21) + 2 * (low 22) + 3 * (low 25) + 2 * (low 26) + 4 * (low 28) + 10 * (low 29) + 10 * (low 30) + 16 * hrow10 + 2 * hrow11 + 2 * hrow12 + 2 * hrow13 + 2 * hrow14 + hrow15 + 4 * hrow16 + 2 * hrow17 + 6 * hrow18 + 2 * hrow19 + 4 * hrow20 + 8 * hrow21 + hrow22 + 2 * hrow23 + 2 * hrow24 + 2 * hrow25 + 7 * hrow26 + 2 * hrow27
  omega

private lemma m10_b5_case2_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force11 : ∀ i, v i ≤ v (i ||| 11))
    (_force19 : ∀ i, v i ≤ v (i ||| 19))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (6 : ℤ) * v 19 + (0 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (12 : ℤ) * v 23 + (0 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (12 : ℤ) * v 27 + (6 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (18 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow10 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow11 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow12 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow13 : v 2 - v 11 ≤ 0 := sub_nonpos.mpr (_force11 2)
  have hrow14 : v 19 - v 27 ≤ 0 := sub_nonpos.mpr (_force11 19)
  have hrow15 : v 0 - v 19 ≤ 0 := sub_nonpos.mpr (_force19 0)
  have hrow16 : v 4 - v 23 ≤ 0 := sub_nonpos.mpr (_force19 4)
  have hrow17 : v 8 - v 27 ≤ 0 := sub_nonpos.mpr (_force19 8)
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (6 : ℤ) * v 19 + (0 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (12 : ℤ) * v 23 + (0 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (12 : ℤ) * v 27 + (6 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (18 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-19 : ℤ) := by
    linear_combination bad + 6 * (low 13) + 6 * (low 14) + 12 * (low 15) + 6 * (low 21) + 6 * (low 22) + 6 * (low 25) + 6 * (low 26) + 6 * (low 28) + 12 * (low 29) + 12 * (low 30) + 18 * hrow10 + 6 * hrow11 + 6 * hrow12 + 6 * hrow13 + 6 * hrow14 + 12 * hrow15 + 6 * hrow16 + 6 * hrow17
  omega

private lemma m10_b5_case2_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_force11 : ∀ i, v i ≤ v (i ||| 11))
    (_force19 : ∀ i, v i ≤ v (i ||| 19))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (14 : ℤ) ≤ (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (14 : ℤ) * v 23 + (2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (14 : ℤ) * v 27 + (8 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (20 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow24 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow25 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow26 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow27 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow28 : v 2 - v 11 ≤ 0 := sub_nonpos.mpr (_force11 2)
  have hrow29 : v 0 - v 19 ≤ 0 := sub_nonpos.mpr (_force19 0)
  have hrow30 : v 4 - v 23 ≤ 0 := sub_nonpos.mpr (_force19 4)
  have hrow31 : v 8 - v 27 ≤ 0 := sub_nonpos.mpr (_force19 8)
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (14 : ℤ) * v 23 + (2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (14 : ℤ) * v 27 + (8 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (20 : ℤ) * v 31 ≤ (13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 2 * (low 3) + 2 * (low 5) + 2 * (low 6) + 2 * (low 7) + 2 * (low 9) + 2 * (low 10) + 4 * (low 11) + 2 * (low 12) + 8 * (low 13) + 8 * (low 14) + 14 * (low 15) + 2 * (low 17) + 2 * (low 18) + 2 * (low 20) + 8 * (low 21) + 8 * (low 22) + 6 * (low 23) + 2 * (low 24) + 8 * (low 25) + 8 * (low 26) + 10 * (low 27) + 8 * (low 28) + 14 * (low 29) + 14 * (low 30) + 20 * hrow24 + 2 * hrow25 + 4 * hrow26 + 4 * hrow27 + 4 * hrow28 + 8 * hrow29 + 4 * hrow30 + 4 * hrow31
  omega

private lemma fiber_m10_b5_case2 (k : ℕ) (hk : k ≤ 5) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen11 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) ∈ D)
    (gen19 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (19 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 4 ≤ k + U.card) :
    (if k = 0 then -14 else if k = 5 then 14 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 20) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have h7D : k = 0 → d 7 ∈ D := by
    intro hk0
    simpa [d] using gen7 ∅ (zero hk0)
  have force11 : ∀ i, v i ≤ v (i ||| 11) := indicator_force D d du gen11
  have h11D : k = 0 → d 11 ∈ D := by
    intro hk0
    simpa [d] using gen11 ∅ (zero hk0)
  have force19 : ∀ i, v i ≤ v (i ||| 19) := indicator_force D d du gen19
  have h19D : k = 0 → d 19 ∈ D := by
    intro hk0
    simpa [d] using gen19 ∅ (zero hk0)
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 11 ∨ i = 19)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hrest⟩
      · exact hi ▸ full
      · rcases hrest with hi0 | hih1 | hih2 | hih3
        · exact hi0 ▸ zero hk0
        · exact hih1 ▸ h7D hk0
        · exact hih2 ▸ h11D hk0
        · exact hih3 ▸ h19D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 20) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (6 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 20) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,11,19,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 11 ∨ i = 19)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m10_b5_case2_layer_0 v bit join force7 force11 force19 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-14 : ℤ) ≤ ((-20 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((-2 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((4 : ℤ) * v 15 + ((-14 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((4 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((10 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 11 ∨ i = 19)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 1 + (d i).card < 4 := by decide +kernel
    have cert := m10_b5_case2_layer_1 v bit join force7 force11 force19 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 11 ∨ i = 19)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 2 + (d i).card < 4 := by decide +kernel
    have cert := m10_b5_case2_layer_2 v bit join force7 force11 force19 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 11 ∨ i = 19)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 3 + (d i).card < 4 := by decide +kernel
    have cert := m10_b5_case2_layer_3 v bit join force7 force11 force19 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 11 ∨ i = 19)) := by decide +kernel
    have cert := m10_b5_case2_layer_4 v bit join force7 force11 force19 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((0 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((18 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7 ∨ i = 11 ∨ i = 19)) := by decide +kernel
    have cert := m10_b5_case2_layer_5 v bit join force7 force11 force19 (fun i hi => stable i (hfx i hi))
    change (14 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((14 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((14 : ℤ) * v 23 + ((2 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((14 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((14 : ℤ) * v 29 + ((14 : ℤ) * v 30 + ((20 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m11_b5_has3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,31] : List ℕ), v i = 1) :
    (-18 : ℤ) ≤ (-24 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow13 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow14 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow15 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow16 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow20 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow21 : v 7 + v 11 - v 15 ≤ 1 := _join 7 11
  have hrow22 : v 7 + v 13 - v 15 ≤ 1 := _join 7 13
  have hrow23 : v 7 + v 14 - v 15 ≤ 1 := _join 7 14
  have hrow24 : v 7 + v 19 - v 23 ≤ 1 := _join 7 19
  have hrow25 : v 7 + v 21 - v 23 ≤ 1 := _join 7 21
  have hrow26 : v 7 + v 22 - v 23 ≤ 1 := _join 7 22
  have hrow27 : v 25 + v 26 - v 27 ≤ 1 := _join 25 26
  have hrow28 : v 25 + v 28 - v 29 ≤ 1 := _join 25 28
  have hrow29 : v 26 + v 28 - v 30 ≤ 1 := _join 26 28
  by_contra! hfail
  have bad : (-24 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-19 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 24 * (high 0) + 16 * hrow1 + 16 * hrow2 + 8 * hrow3 + 16 * hrow4 + 8 * hrow5 + 8 * hrow6 + 12 * hrow7 + 18 * hrow8 + 10 * hrow9 + 10 * hrow10 + 10 * hrow11 + 18 * hrow12 + 10 * hrow13 + 10 * hrow14 + 10 * hrow15 + 12 * hrow16 + 2 * (low 27) + 2 * (low 29) + 2 * (low 30) + 12 * hrow20 + 2 * hrow21 + 2 * hrow22 + 2 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * hrow27 + 2 * hrow28 + 2 * hrow29
  omega

private lemma m11_b5_has3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-22 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-16 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow14 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow15 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow16 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow18 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow19 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow20 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow22 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow25 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-22 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-16 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 22 * hrow0 + 14 * hrow1 + 14 * hrow2 + 6 * hrow3 + 14 * hrow4 + 6 * hrow5 + 6 * hrow6 + 2 * (low 7) + 16 * hrow8 + 8 * hrow9 + 8 * hrow10 + 8 * hrow11 + 8 * (low 15) + 16 * hrow13 + 8 * hrow14 + 8 * hrow15 + 8 * hrow16 + 8 * (low 23) + 10 * hrow18 + 2 * hrow19 + 2 * hrow20 + 6 * (low 27) + 2 * hrow22 + 6 * (low 29) + 6 * (low 30) + 14 * hrow25
  omega

private lemma m11_b5_has3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-20 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow16 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow17 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow18 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow20 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow24 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow28 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-20 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (8 : ℤ) * v 27 + (0 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination bad + 20 * hrow0 + 12 * hrow1 + 12 * hrow2 + 4 * hrow3 + 12 * hrow4 + 4 * hrow5 + 4 * hrow6 + 4 * (low 7) + 14 * hrow8 + 6 * hrow9 + 6 * hrow10 + 2 * (low 11) + 6 * hrow12 + 2 * (low 13) + 2 * (low 14) + 10 * (low 15) + 14 * hrow16 + 6 * hrow17 + 6 * hrow18 + 2 * (low 19) + 6 * hrow20 + 2 * (low 21) + 2 * (low 22) + 10 * (low 23) + 8 * hrow24 + 8 * (low 27) + 8 * (low 29) + 8 * (low 30) + 16 * hrow28
  omega

private lemma m11_b5_has3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (12 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (10 : ℤ) * v 27 + (2 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (18 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow18 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow19 : v 5 + v 24 - v 29 ≤ 1 := _join 5 24
  have hrow20 : v 17 + v 24 - v 25 ≤ 1 := _join 17 24
  have hrow21 : v 20 + v 24 - v 28 ≤ 1 := _join 20 24
  have hrow22 : v 3 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 3)
  have hrow23 : v 6 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 6)
  have hrow24 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 9)
  have hrow25 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 10)
  have hrow26 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 12)
  have hrow27 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow28 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow29 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (12 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (10 : ℤ) * v 27 + (2 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (18 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 18 * hrow0 + 10 * hrow1 + 10 * hrow2 + 10 * hrow3 + 2 * (low 7) + 12 * hrow5 + 4 * (low 11) + 4 * (low 13) + 4 * (low 14) + 12 * hrow9 + 4 * (low 19) + 4 * (low 21) + 4 * (low 22) + 4 * (low 23) + 2 * (low 26) + 10 * (low 27) + 8 * (low 29) + 10 * (low 30) + 18 * hrow18 + 2 * hrow19 + 2 * hrow20 + 2 * hrow21 + 2 * hrow22 + 2 * hrow23 + 4 * hrow24 + 4 * hrow25 + 4 * hrow26 + 2 * hrow27 + 4 * hrow28 + 2 * hrow29
  omega

private lemma m11_b5_has3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (14 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (12 : ℤ) * v 27 + (4 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (20 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow13 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow14 : v 1 + v 10 - v 11 ≤ 1 := _join 1 10
  have hrow15 : v 1 + v 20 - v 21 ≤ 1 := _join 1 20
  have hrow16 : v 2 + v 24 - v 26 ≤ 1 := _join 2 24
  have hrow17 : v 4 + v 9 - v 13 ≤ 1 := _join 4 9
  have hrow18 : v 4 + v 16 - v 20 ≤ 1 := _join 4 16
  have hrow19 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow20 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow21 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow22 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 12)
  have hrow23 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow24 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow25 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow26 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (14 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (12 : ℤ) * v 27 + (4 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (20 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 4 * (low 11) + 4 * (low 13) + 6 * (low 14) + 2 * (low 15) + 6 * (low 19) + 4 * (low 21) + 6 * (low 22) + 4 * (low 25) + 12 * (low 27) + 4 * (low 28) + 12 * (low 29) + 12 * (low 30) + 20 * hrow13 + 2 * hrow14 + 2 * hrow15 + 4 * hrow16 + 2 * hrow17 + 6 * hrow18 + 4 * hrow19 + 4 * hrow20 + 10 * hrow21 + 2 * hrow22 + 4 * hrow23 + 2 * hrow24 + 2 * hrow25 + 6 * hrow26
  omega

private lemma m11_b5_has3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (8 : ℤ) * v 11 + (0 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (8 : ℤ) * v 19 + (0 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (16 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (14 : ℤ) * v 27 + (6 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (22 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow15 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow16 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow17 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow18 : v 1 + v 24 - v 25 ≤ 1 := _join 1 24
  have hrow19 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow20 : v 2 + v 24 - v 26 ≤ 1 := _join 2 24
  have hrow21 : v 3 + v 16 - v 19 ≤ 1 := _join 3 16
  have hrow22 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow23 : v 5 + v 12 - v 13 ≤ 1 := _join 5 12
  have hrow24 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow25 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow26 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (8 : ℤ) * v 11 + (0 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (8 : ℤ) * v 19 + (0 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (16 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (14 : ℤ) * v 27 + (6 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (22 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-14 : ℤ) := by
    linear_combination 2 * bad + 8 * (high 0) + 16 * (low 11) + 14 * (low 13) + 16 * (low 14) + 18 * (low 15) + 15 * (low 19) + 16 * (low 21) + 16 * (low 22) + 17 * (low 23) + 11 * (low 25) + 9 * (low 26) + 28 * (low 27) + 12 * (low 28) + 28 * (low 29) + 28 * (low 30) + 44 * hrow15 + 5 * hrow16 + 6 * hrow17 + hrow18 + 4 * hrow19 + 3 * hrow20 + hrow21 + 2 * hrow22 + 2 * hrow23 + 20 * hrow24 + 14 * hrow25 + 15 * hrow26
  omega

private lemma m11_b5_has3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (18 : ℤ) ≤ (-12 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (10 : ℤ) * v 11 + (2 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (10 : ℤ) * v 19 + (2 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (18 : ℤ) * v 23 + (0 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (16 : ℤ) * v 27 + (8 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (24 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow23 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow24 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow25 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow26 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow27 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow28 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow29 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (10 : ℤ) * v 11 + (2 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (10 : ℤ) * v 19 + (2 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (18 : ℤ) * v 23 + (0 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (16 : ℤ) * v 27 + (8 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (24 : ℤ) * v 31 ≤ (17 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * (low 3) + 2 * (low 5) + 2 * (low 6) + 2 * (low 9) + 2 * (low 10) + 10 * (low 11) + 2 * (low 12) + 10 * (low 13) + 10 * (low 14) + 12 * (low 15) + 2 * (low 17) + 2 * (low 18) + 10 * (low 19) + 2 * (low 20) + 10 * (low 21) + 10 * (low 22) + 12 * (low 23) + 8 * (low 25) + 8 * (low 26) + 16 * (low 27) + 8 * (low 28) + 16 * (low 29) + 16 * (low 30) + 24 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 12 * hrow27 + 6 * hrow28 + 6 * hrow29
  omega

private lemma fiber_m11_b5_has3 (k : ℕ) (hk : k ≤ 6) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 5 ≤ k + U.card) :
    (if k = 0 then -18 else if k = 6 then 18 else 0 : ℤ) ≤
      ∑ U ∈ D, (2 * ((U ∩ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val))).card : ℤ) + 6 * (U.card : ℤ) + 2 * (k : ℤ) - 24) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have h7D : k = 0 → d 7 ∈ D := by
    intro hk0
    simpa [d] using gen7 ∅ (zero hk0)
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ i = 7)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hrest⟩
      · exact hi ▸ full
      · rcases hrest with hi0 | hih
        · exact hi0 ▸ zero hk0
        · exact hih ▸ h7D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 5) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hpopT : ∀ i ∈ List.range 32, (((d i ∩ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val))).card) : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (2 * (((d i ∩ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val))).card) : ℤ) + 6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 24) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (2 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) + 6 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 24) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi, hpopT i hi]
  rw [hmap_eq]
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m11_b5_has3_layer_0 v bit join force7 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-18 : ℤ) ≤ ((-24 : ℤ) * v 0 + ((-16 : ℤ) * v 1 + ((-16 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-16 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-18 : ℤ) * v 8 + ((-10 : ℤ) * v 9 + ((-10 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-10 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-18 : ℤ) * v 16 + ((-10 : ℤ) * v 17 + ((-10 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-10 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-12 : ℤ) * v 24 + ((-4 : ℤ) * v 25 + ((-4 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((-4 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 1 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_has3_layer_1 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-22 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-16 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-16 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-10 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 2 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_has3_layer_2 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-20 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-14 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 3 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_has3_layer_3 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((18 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 4 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_has3_layer_4 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((14 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((14 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((20 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m11_b5_has3_layer_5 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((16 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((16 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((14 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((14 : ℤ) * v 29 + ((14 : ℤ) * v 30 + ((22 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m11_b5_has3_layer_6 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (18 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((18 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((10 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((10 : ℤ) * v 21 + ((10 : ℤ) * v 22 + ((18 : ℤ) * v 23 + ((0 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((16 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((16 : ℤ) * v 29 + ((16 : ℤ) * v 30 + ((24 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m11_b5_no3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15,31] : List ℕ), v i = 1) :
    (-14 : ℤ) ≤ (-16 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (0 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-4 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-4 : ℤ) * v 21 + (-4 : ℤ) * v 22 + (0 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (0 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (0 : ℤ) * v 29 + (0 : ℤ) * v 30 + (4 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow14 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  have hrow15 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow16 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow17 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow18 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow19 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow20 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow21 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow22 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow23 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow24 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow25 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow26 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (0 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-4 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-4 : ℤ) * v 21 + (-4 : ℤ) * v 22 + (0 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (0 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (0 : ℤ) * v 29 + (0 : ℤ) * v 30 + (4 : ℤ) * v 31 ≤ (-15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-3 : ℤ) := by
    linear_combination bad + 16 * (high 0) + 12 * hrow1 + 12 * hrow2 + 8 * hrow3 + 12 * hrow4 + 8 * hrow5 + 8 * hrow6 + 4 * hrow7 + 12 * hrow8 + 8 * hrow9 + 8 * hrow10 + 4 * hrow11 + 8 * hrow12 + 4 * hrow13 + 4 * hrow14 + 12 * hrow15 + 8 * hrow16 + 8 * hrow17 + 4 * hrow18 + 8 * hrow19 + 4 * hrow20 + 4 * hrow21 + 8 * hrow22 + 4 * hrow23 + 4 * hrow24 + 4 * hrow25 + 4 * hrow26
  omega

private lemma m11_b5_no3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (2 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (2 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (2 : ℤ) * v 29 + (2 : ℤ) * v 30 + (6 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow14 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  have hrow16 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow17 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow18 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow19 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow20 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow21 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow22 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow24 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow25 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow26 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow28 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (2 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (2 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (2 : ℤ) * v 29 + (2 : ℤ) * v 30 + (6 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 10 * hrow1 + 10 * hrow2 + 6 * hrow3 + 10 * hrow4 + 6 * hrow5 + 6 * hrow6 + 2 * hrow7 + 10 * hrow8 + 6 * hrow9 + 6 * hrow10 + 2 * hrow11 + 6 * hrow12 + 2 * hrow13 + 2 * hrow14 + 2 * (low 15) + 10 * hrow16 + 6 * hrow17 + 6 * hrow18 + 2 * hrow19 + 6 * hrow20 + 2 * hrow21 + 2 * hrow22 + 2 * (low 23) + 6 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * (low 27) + 2 * hrow28 + 2 * (low 29) + 2 * (low 30) + 6 * hrow31
  omega

private lemma m11_b5_no3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (4 : ℤ) * v 27 + (0 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (8 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow9 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow10 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow13 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow14 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow15 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow17 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow21 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (4 : ℤ) * v 27 + (0 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (8 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 12 * hrow0 + 8 * hrow1 + 8 * hrow2 + 4 * hrow3 + 8 * hrow4 + 4 * hrow5 + 4 * hrow6 + 8 * hrow7 + 4 * hrow8 + 4 * hrow9 + 4 * hrow10 + 4 * (low 15) + 8 * hrow12 + 4 * hrow13 + 4 * hrow14 + 4 * hrow15 + 4 * (low 23) + 4 * hrow17 + 4 * (low 27) + 4 * (low 29) + 4 * (low 30) + 8 * hrow21
  omega

private lemma m11_b5_no3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (10 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow18 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow19 : v 3 + v 9 - v 11 ≤ 1 := _join 3 9
  have hrow20 : v 3 + v 10 - v 11 ≤ 1 := _join 3 10
  have hrow21 : v 6 + v 17 - v 23 ≤ 1 := _join 6 17
  have hrow22 : v 10 + v 18 - v 26 ≤ 1 := _join 10 18
  have hrow23 : v 17 + v 18 - v 19 ≤ 1 := _join 17 18
  have hrow24 : v 20 + v 24 - v 28 ≤ 1 := _join 20 24
  have hrow25 : v 5 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 5)
  have hrow26 : v 6 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 6)
  have hrow27 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 9)
  have hrow28 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 12)
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (10 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-4 : ℤ) := by
    linear_combination bad + 10 * hrow0 + 6 * hrow1 + 6 * hrow2 + 6 * hrow3 + 2 * (low 7) + 6 * hrow5 + 2 * (low 13) + 2 * (low 14) + 6 * hrow8 + (low 19) + 2 * (low 21) + 2 * (low 22) + 5 * (low 23) + 2 * (low 25) + (low 26) + 6 * (low 27) + 6 * (low 29) + 6 * (low 30) + 10 * hrow18 + hrow19 + hrow20 + hrow21 + hrow22 + hrow23 + 2 * hrow24 + 2 * hrow25 + hrow26 + hrow27 + 2 * hrow28
  omega

private lemma m11_b5_no3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (4 : ℤ) * v 19 + (0 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (8 : ℤ) * v 23 + (0 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (8 : ℤ) * v 27 + (4 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow14 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow15 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow16 : v 3 + v 16 - v 19 ≤ 1 := _join 3 16
  have hrow17 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 4)
  have hrow18 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 8)
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (4 : ℤ) * v 19 + (0 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (8 : ℤ) * v 23 + (0 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (8 : ℤ) * v 27 + (4 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 8 * hrow0 + 4 * (low 7) + 4 * (low 11) + 4 * (low 13) + 4 * (low 14) + 4 * (low 21) + 4 * (low 22) + 8 * (low 23) + 4 * (low 25) + 4 * (low 26) + 8 * (low 27) + 4 * (low 28) + 8 * (low 29) + 8 * (low 30) + 12 * hrow14 + 4 * hrow15 + 4 * hrow16 + 4 * hrow17 + 4 * hrow18
  omega

private lemma m11_b5_no3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (10 : ℤ) * v 23 + (2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (10 : ℤ) * v 27 + (6 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow24 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow25 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow26 : v 2 + v 16 - v 18 ≤ 1 := _join 2 16
  have hrow27 : v 8 + v 16 - v 24 ≤ 1 := _join 8 16
  have hrow28 : v 0 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 0)
  have hrow29 : v 1 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 1)
  have hrow30 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 4)
  have hrow31 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 8)
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (10 : ℤ) * v 23 + (2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (10 : ℤ) * v 27 + (6 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-12 : ℤ) := by
    linear_combination bad + 2 * (low 3) + 2 * (low 5) + (low 6) + 6 * (low 7) + 2 * (low 9) + 2 * (low 10) + 6 * (low 11) + 2 * (low 12) + 6 * (low 13) + 6 * (low 14) + 2 * (low 17) + (low 18) + 6 * (low 19) + 2 * (low 20) + 6 * (low 21) + 6 * (low 22) + 10 * (low 23) + (low 24) + 6 * (low 25) + 6 * (low 26) + 10 * (low 27) + 6 * (low 28) + 10 * (low 29) + 10 * (low 30) + 14 * hrow24 + hrow25 + hrow26 + hrow27 + 6 * hrow28 + 2 * hrow29 + hrow30 + hrow31
  omega

private lemma m11_b5_no3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (14 : ℤ) ≤ (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 + (0 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (12 : ℤ) * v 23 + (4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (12 : ℤ) * v 27 + (8 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow25 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow26 : v 0 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 0)
  by_contra! hfail
  have bad : (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 + (0 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (12 : ℤ) * v 23 + (4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (12 : ℤ) * v 27 + (8 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-3 : ℤ) := by
    linear_combination bad + 4 * (low 3) + 4 * (low 5) + 4 * (low 6) + 8 * (low 7) + 4 * (low 9) + 4 * (low 10) + 8 * (low 11) + 4 * (low 12) + 8 * (low 13) + 8 * (low 14) + 8 * (low 15) + 4 * (low 17) + 4 * (low 18) + 8 * (low 19) + 4 * (low 20) + 8 * (low 21) + 8 * (low 22) + 12 * (low 23) + 4 * (low 24) + 8 * (low 25) + 8 * (low 26) + 12 * (low 27) + 8 * (low 28) + 12 * (low 29) + 12 * (low 30) + 16 * hrow25 + 4 * hrow26
  omega

private lemma fiber_m11_b5_no3 (k : ℕ) (hk : k ≤ 6) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen15 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 4 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 5 ≤ k + U.card) :
    (if k = 0 then -14 else if k = 6 then 14 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 16) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force15 : ∀ i, v i ≤ v (i ||| 15) := indicator_force D d du gen15
  have h15D : k = 0 → d 15 ∈ D := by
    intro hk0
    simpa [d] using gen15 ∅ (zero hk0)
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ i = 15)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hrest⟩
      · exact hi ▸ full
      · rcases hrest with hi0 | hih
        · exact hi0 ▸ zero hk0
        · exact hih ▸ h15D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 5) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 16) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 16) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hfx : ∀ i ∈ ([0,15,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 0 < (d i).card ∧ (d i).card < 4 := by decide +kernel
    have cert := m11_b5_no3_layer_0 v bit join force15 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-14 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((-4 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((-4 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((-4 : ℤ) * v 13 + ((-4 : ℤ) * v 14 + ((0 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((-4 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((-4 : ℤ) * v 21 + ((-4 : ℤ) * v 22 + ((0 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((-4 : ℤ) * v 25 + ((-4 : ℤ) * v 26 + ((0 : ℤ) * v 27 + ((-4 : ℤ) * v 28 + ((0 : ℤ) * v 29 + ((0 : ℤ) * v 30 + ((4 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 1 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_no3_layer_1 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((-2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((2 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((2 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((2 : ℤ) * v 29 + ((2 : ℤ) * v 30 + ((6 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 2 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_no3_layer_2 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((4 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((4 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((8 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 3 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_no3_layer_3 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((10 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 4 + (d i).card < 5 := by decide +kernel
    have cert := m11_b5_no3_layer_4 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((0 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m11_b5_no3_layer_5 v bit join force15 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-2 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((2 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m11_b5_no3_layer_6 v bit join force15 (fun i hi => stable i (hfx i hi))
    change (14 : ℤ) ≤ ((-4 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((0 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((0 : ℤ) * v 16 + ((4 : ℤ) * v 17 + ((4 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((4 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((4 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m12_b3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7] : List ℕ), v i = 1) :
    (-18 : ℤ) ≤ (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 ≤ (-19 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 18 * (high 0) + 12 * hrow1 + 12 * hrow2 + 6 * hrow3 + 12 * hrow4 + 6 * hrow5 + 6 * hrow6
  omega

private lemma m12_b3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-3 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 10 * hrow1 + 10 * hrow2 + 4 * hrow3 + 10 * hrow4 + 4 * hrow5 + 4 * hrow6 + 2 * hrow7
  omega

private lemma m12_b3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 8 * hrow1 + 8 * hrow2 + 2 * hrow3 + 8 * hrow4 + 2 * hrow5 + 2 * hrow6 + 4 * hrow7
  omega

private lemma m12_b3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow4 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 12 * hrow0 + 6 * hrow1 + 6 * hrow2 + 6 * hrow3 + 6 * hrow4
  omega

private lemma m12_b3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 10 * hrow0 + 4 * hrow1 + 4 * hrow2 + 2 * (low 3) + 4 * hrow4 + 2 * (low 5) + 2 * (low 6) + 8 * hrow7
  omega

private lemma m12_b3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (10 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow4 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow5 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow6 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow7 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (10 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-8 : ℤ) := by
    linear_combination bad + 8 * hrow0 + 3 * (low 3) + 3 * (low 5) + 3 * (low 6) + 10 * hrow4 + hrow5 + hrow6 + hrow7
  omega

private lemma m12_b3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (6 : ℤ) * v 3 + (0 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (12 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow4 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (6 : ℤ) * v 3 + (0 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (12 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 6 * (high 0) + 6 * (low 3) + 6 * (low 5) + 6 * (low 6) + 12 * hrow4
  omega

private lemma m12_b3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-4 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (8 : ℤ) * v 3 + (2 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (14 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-4 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (8 : ℤ) * v 3 + (2 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (14 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 4 * (high 0) + 2 * (low 1) + 2 * (low 2) + 8 * (low 3) + 2 * (low 4) + 8 * (low 5) + 8 * (low 6) + 14 * hrow7
  omega

private lemma m12_b3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-2 : ℤ) * v 0 + (4 : ℤ) * v 1 + (4 : ℤ) * v 2 + (10 : ℤ) * v 3 + (4 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (16 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-2 : ℤ) * v 0 + (4 : ℤ) * v 1 + (4 : ℤ) * v 2 + (10 : ℤ) * v 3 + (4 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (16 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 2 * (high 0) + 4 * (low 1) + 4 * (low 2) + 10 * (low 3) + 4 * (low 4) + 10 * (low 5) + 10 * (low 6) + 16 * hrow7
  omega

private lemma m12_b3_layer_9 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (18 : ℤ) ≤ (0 : ℤ) * v 0 + (6 : ℤ) * v 1 + (6 : ℤ) * v 2 + (12 : ℤ) * v 3 + (6 : ℤ) * v 4 + (12 : ℤ) * v 5 + (12 : ℤ) * v 6 + (18 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow6 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (0 : ℤ) * v 0 + (6 : ℤ) * v 1 + (6 : ℤ) * v 2 + (12 : ℤ) * v 3 + (6 : ℤ) * v 4 + (12 : ℤ) * v 5 + (12 : ℤ) * v 6 + (18 : ℤ) * v 7 ≤ (17 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 6 * (low 1) + 6 * (low 2) + 12 * (low 3) + 6 * (low 4) + 12 * (low 5) + 12 * (low 6) + 18 * hrow6
  omega

private lemma fiber_m12_b3 (k : ℕ) (hk : k ≤ 9) (D : Finset (Finset (Fin 3)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 6 ≤ k + U.card) :
    (if k = 0 then -18 else if k = 9 then 18 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 18) := by
  let d (i : ℕ) : Finset (Fin 3) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 3
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hrest⟩
      · exact hi ▸ full
      · exact hrest ▸ zero hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 6) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 8).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 8).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 8, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 8).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 18) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 8).map (fun i => (6 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 18) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m12_b3_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-18 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((0 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), 1 + (d i).card < 6 := by decide +kernel
    have cert := m12_b3_layer_1 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((2 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), 2 + (d i).card < 6 := by decide +kernel
    have cert := m12_b3_layer_2 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), 3 + (d i).card < 6 := by decide +kernel
    have cert := m12_b3_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((6 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4] : List ℕ), 4 + (d i).card < 6 := by decide +kernel
    have cert := m12_b3_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((8 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 5 + (d i).card < 6 := by decide +kernel
    have cert := m12_b3_layer_5 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((10 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅)) := by decide +kernel
    have cert := m12_b3_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((12 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅)) := by decide +kernel
    have cert := m12_b3_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-4 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((8 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((8 : ℤ) * v 5 + ((8 : ℤ) * v 6 + ((14 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (8 = 0 ∧ (d i = ∅)) := by decide +kernel
    have cert := m12_b3_layer_8 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-2 : ℤ) * v 0 + ((4 : ℤ) * v 1 + ((4 : ℤ) * v 2 + ((10 : ℤ) * v 3 + ((4 : ℤ) * v 4 + ((10 : ℤ) * v 5 + ((10 : ℤ) * v 6 + ((16 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (9 = 0 ∧ (d i = ∅)) := by decide +kernel
    have cert := m12_b3_layer_9 v bit join (fun i hi => stable i (hfx i hi))
    change (18 : ℤ) ≤ ((0 : ℤ) * v 0 + ((6 : ℤ) * v 1 + ((6 : ℤ) * v 2 + ((12 : ℤ) * v 3 + ((6 : ℤ) * v 4 + ((12 : ℤ) * v 5 + ((12 : ℤ) * v 6 + ((18 : ℤ) * v 7 + 0))))))))
    linarith only [cert]

private lemma m12_b4_has3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,15] : List ℕ), v i = 1) :
    (-20 : ℤ) ≤ (-22 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (6 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-22 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (6 : ℤ) * v 15 ≤ (-21 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 22 * (high 0) + 14 * hrow1 + 14 * hrow2 + 6 * hrow3 + 14 * hrow4 + 6 * hrow5 + 6 * hrow6 + 2 * hrow7 + 18 * hrow8 + 10 * hrow9 + 10 * hrow10 + 2 * (high 11) + 10 * hrow12 + 2 * (high 13) + 2 * (high 14) + 6 * hrow15
  omega

private lemma m12_b4_has3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-20 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (8 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-20 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (8 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 20 * hrow0 + 12 * hrow1 + 12 * hrow2 + 4 * hrow3 + 12 * hrow4 + 4 * hrow5 + 4 * hrow6 + 4 * (low 7) + 16 * hrow8 + 8 * hrow9 + 8 * hrow10 + 8 * hrow11 + 8 * hrow12
  omega

private lemma m12_b4_has3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (10 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (10 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 18 * hrow0 + 10 * hrow1 + 10 * hrow2 + 2 * hrow3 + 10 * hrow4 + 2 * hrow5 + 2 * hrow6 + 6 * (low 7) + 14 * hrow8 + 6 * hrow9 + 6 * hrow10 + 2 * (low 11) + 6 * hrow12 + 2 * (low 13) + 2 * (low 14) + 10 * hrow15
  omega

private lemma m12_b4_has3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (12 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow6 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow7 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow9 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (12 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 8 * hrow1 + 8 * hrow2 + 8 * hrow3 + 8 * (low 7) + 12 * hrow5 + 4 * hrow6 + 4 * hrow7 + 4 * (low 11) + 4 * hrow9 + 4 * (low 13) + 4 * (low 14) + 12 * hrow12
  omega

private lemma m12_b4_has3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (14 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow12 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow13 : v 9 + v 10 - v 11 ≤ 1 := _join 9 10
  have hrow14 : v 9 + v 12 - v 13 ≤ 1 := _join 9 12
  have hrow15 : v 10 + v 12 - v 14 ≤ 1 := _join 10 12
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (14 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-12 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 6 * hrow1 + 6 * hrow2 + 2 * (low 3) + 6 * hrow4 + 2 * (low 5) + 2 * (low 6) + 10 * (low 7) + 10 * hrow8 + 5 * (low 11) + 5 * (low 13) + 5 * (low 14) + 14 * hrow12 + hrow13 + hrow14 + hrow15
  omega

private lemma m12_b4_has3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (8 : ℤ) * v 11 + (0 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (16 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow6 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow7 : v 3 + v 8 - v 11 ≤ 1 := _join 3 8
  have hrow8 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow9 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow10 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (8 : ℤ) * v 11 + (0 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (16 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 12 * hrow0 + 12 * (low 3) + 4 * (low 5) + 4 * (low 6) + 8 * (low 13) + 8 * (low 14) + 16 * hrow6 + 8 * hrow7 + 4 * hrow8 + 4 * hrow9 + 4 * hrow10
  omega

private lemma m12_b4_has3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (10 : ℤ) * v 11 + (2 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (18 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow8 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow9 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow10 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow11 : v 5 + v 8 - v 13 ≤ 1 := _join 5 8
  have hrow12 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow13 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (10 : ℤ) * v 11 + (2 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (18 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 6 * (low 3) + 8 * (low 5) + 6 * (low 6) + 2 * (low 7) + 2 * (low 10) + 10 * (low 11) + 8 * (low 13) + 10 * (low 14) + 18 * hrow8 + 2 * hrow9 + 2 * hrow10 + 2 * hrow11 + 10 * hrow12 + 2 * hrow13
  omega

private lemma m12_b4_has3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (8 : ℤ) * v 3 + (0 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (12 : ℤ) * v 11 + (4 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (20 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow11 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow12 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (8 : ℤ) * v 3 + (0 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (12 : ℤ) * v 11 + (4 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (20 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination bad + 8 * (low 3) + 8 * (low 5) + 8 * (low 6) + 8 * (low 7) + 4 * (high 8) + 4 * (low 9) + 4 * (low 10) + 12 * (low 11) + 4 * (low 12) + 12 * (low 13) + 12 * (low 14) + 20 * hrow11 + 8 * hrow12
  omega

private lemma m12_b4_has3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (20 : ℤ) ≤ (-6 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (10 : ℤ) * v 3 + (2 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (18 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (14 : ℤ) * v 11 + (6 : ℤ) * v 12 + (14 : ℤ) * v 13 + (14 : ℤ) * v 14 + (22 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow14 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow15 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (10 : ℤ) * v 3 + (2 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (18 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (14 : ℤ) * v 11 + (6 : ℤ) * v 12 + (14 : ℤ) * v 13 + (14 : ℤ) * v 14 + (22 : ℤ) * v 15 ≤ (19 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * (low 1) + 2 * (low 2) + 10 * (low 3) + 2 * (low 4) + 10 * (low 5) + 10 * (low 6) + 12 * (low 7) + 2 * (high 8) + 6 * (low 9) + 6 * (low 10) + 14 * (low 11) + 6 * (low 12) + 14 * (low 13) + 14 * (low 14) + 22 * hrow14 + 6 * hrow15
  omega

private lemma fiber_m12_b4_has3 (k : ℕ) (hk : k ≤ 8) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 6 ≤ k + U.card) :
    (if k = 0 then -20 else if k = 8 then 20 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * ((U ∩ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val))).card : ℤ) + 4 * (U.card : ℤ) + 2 * (k : ℤ) - 22) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have h7D : k = 0 → d 7 ∈ D := by
    intro hk0
    simpa [d] using gen7 ∅ (zero hk0)
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ i = 7)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hrest⟩
      · exact hi ▸ full
      · rcases hrest with hi0 | hih
        · exact hi0 ▸ zero hk0
        · exact hih ▸ h7D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 6) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 16, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) := by decide +kernel
  have hpopT : ∀ i ∈ List.range 16, (((d i ∩ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val))).card) : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 16).map (fun i => (4 * (((d i ∩ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val))).card) : ℤ) + 4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 22) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 16).map (fun i => (4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) + 4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 22) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi, hpopT i hi]
  rw [hmap_eq]
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m12_b4_has3_layer_0 v bit join force7 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-20 : ℤ) ≤ ((-22 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-18 : ℤ) * v 8 + ((-10 : ℤ) * v 9 + ((-10 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-10 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 1 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_has3_layer_1 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-20 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-16 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((8 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 2 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_has3_layer_2 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 3 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_has3_layer_3 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((12 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 4 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_has3_layer_4 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((14 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 5 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_has3_layer_5 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((16 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b4_has3_layer_6 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((14 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((18 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b4_has3_layer_7 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((8 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((8 : ℤ) * v 5 + ((8 : ℤ) * v 6 + ((16 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((12 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((12 : ℤ) * v 13 + ((12 : ℤ) * v 14 + ((20 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (8 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b4_has3_layer_8 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (20 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((10 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((10 : ℤ) * v 5 + ((10 : ℤ) * v 6 + ((18 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((6 : ℤ) * v 9 + ((6 : ℤ) * v 10 + ((14 : ℤ) * v 11 + ((6 : ℤ) * v 12 + ((14 : ℤ) * v 13 + ((14 : ℤ) * v 14 + ((22 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m12_b4_no3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15] : List ℕ), v i = 1) :
    (-16 : ℤ) ≤ (-16 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (0 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow14 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (0 : ℤ) * v 15 ≤ (-17 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 16 * (high 0) + 12 * hrow1 + 12 * hrow2 + 8 * hrow3 + 12 * hrow4 + 8 * hrow5 + 8 * hrow6 + 4 * hrow7 + 12 * hrow8 + 8 * hrow9 + 8 * hrow10 + 4 * hrow11 + 8 * hrow12 + 4 * hrow13 + 4 * hrow14
  omega

private lemma m12_b4_no3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow13 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow14 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (-2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (2 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-3 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 10 * hrow1 + 10 * hrow2 + 6 * hrow3 + 10 * hrow4 + 6 * hrow5 + 6 * hrow6 + 2 * hrow7 + 10 * hrow8 + 6 * hrow9 + 6 * hrow10 + 2 * hrow11 + 6 * hrow12 + 2 * hrow13 + 2 * hrow14 + 2 * hrow15
  omega

private lemma m12_b4_no3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow9 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow10 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow11 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (4 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 12 * hrow0 + 8 * hrow1 + 8 * hrow2 + 4 * hrow3 + 8 * hrow4 + 4 * hrow5 + 4 * hrow6 + 8 * hrow7 + 4 * hrow8 + 4 * hrow9 + 4 * hrow10 + 4 * hrow11
  omega

private lemma m12_b4_no3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 10 * hrow0 + 6 * hrow1 + 6 * hrow2 + 2 * hrow3 + 6 * hrow4 + 2 * hrow5 + 2 * hrow6 + 2 * (low 7) + 6 * hrow8 + 2 * hrow9 + 2 * hrow10 + 2 * (low 11) + 2 * hrow12 + 2 * (low 13) + 2 * (low 14) + 6 * hrow15
  omega

private lemma m12_b4_no3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 8 * hrow0 + 4 * hrow1 + 4 * hrow2 + 4 * hrow3 + 4 * (low 7) + 4 * hrow5 + 4 * (low 11) + 4 * (low 13) + 4 * (low 14) + 8 * hrow9
  omega

private lemma m12_b4_no3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow9 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow10 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow11 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 6 * hrow0 + 2 * (low 3) + 2 * (low 5) + 6 * (low 7) + 2 * (low 10) + 6 * (low 11) + 2 * (low 12) + 6 * (low 13) + 6 * (low 14) + 10 * hrow9 + 2 * hrow10 + 2 * hrow11
  omega

private lemma m12_b4_no3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow11 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 4 * (high 0) + 4 * (low 3) + 4 * (low 5) + 4 * (low 6) + 8 * (low 7) + 4 * (low 9) + 4 * (low 10) + 8 * (low 11) + 4 * (low 12) + 8 * (low 13) + 8 * (low 14) + 12 * hrow11
  omega

private lemma m12_b4_no3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-2 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (10 : ℤ) * v 7 + (2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (10 : ℤ) * v 11 + (6 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (14 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-2 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (10 : ℤ) * v 7 + (2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (10 : ℤ) * v 11 + (6 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (14 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 2 * (high 0) + 2 * (low 1) + 2 * (low 2) + 6 * (low 3) + 2 * (low 4) + 6 * (low 5) + 6 * (low 6) + 10 * (low 7) + 2 * (low 8) + 6 * (low 9) + 6 * (low 10) + 10 * (low 11) + 6 * (low 12) + 10 * (low 13) + 10 * (low 14) + 14 * hrow15
  omega

private lemma m12_b4_no3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (16 : ℤ) ≤ (0 : ℤ) * v 0 + (4 : ℤ) * v 1 + (4 : ℤ) * v 2 + (8 : ℤ) * v 3 + (4 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (12 : ℤ) * v 7 + (4 : ℤ) * v 8 + (8 : ℤ) * v 9 + (8 : ℤ) * v 10 + (12 : ℤ) * v 11 + (8 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (16 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow14 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (0 : ℤ) * v 0 + (4 : ℤ) * v 1 + (4 : ℤ) * v 2 + (8 : ℤ) * v 3 + (4 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (12 : ℤ) * v 7 + (4 : ℤ) * v 8 + (8 : ℤ) * v 9 + (8 : ℤ) * v 10 + (12 : ℤ) * v 11 + (8 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (16 : ℤ) * v 15 ≤ (15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 4 * (low 1) + 4 * (low 2) + 8 * (low 3) + 4 * (low 4) + 8 * (low 5) + 8 * (low 6) + 12 * (low 7) + 4 * (low 8) + 8 * (low 9) + 8 * (low 10) + 12 * (low 11) + 8 * (low 12) + 12 * (low 13) + 12 * (low 14) + 16 * hrow14
  omega

private lemma fiber_m12_b4_no3 (k : ℕ) (hk : k ≤ 8) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 4 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 6 ≤ k + U.card) :
    (if k = 0 then -16 else if k = 8 then 16 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 16) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hrest⟩
      · exact hi ▸ full
      · exact hrest ▸ zero hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 6) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 16, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 16).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 16) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 16).map (fun i => (4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 16) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hfx : ∀ i ∈ ([0,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 0 < (d i).card ∧ (d i).card < 4 := by decide +kernel
    have cert := m12_b4_no3_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-16 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((-4 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((-4 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((-4 : ℤ) * v 13 + ((-4 : ℤ) * v 14 + ((0 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 1 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_no3_layer_1 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((-2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((2 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 2 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_no3_layer_2 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((4 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 3 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_no3_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 4 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_no3_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((8 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 5 + (d i).card < 6 := by decide +kernel
    have cert := m12_b4_no3_layer_5 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((10 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅)) := by decide +kernel
    have cert := m12_b4_no3_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-4 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((0 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((12 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅)) := by decide +kernel
    have cert := m12_b4_no3_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-2 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((2 : ℤ) * v 8 + ((6 : ℤ) * v 9 + ((6 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((6 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((14 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (8 = 0 ∧ (d i = ∅)) := by decide +kernel
    have cert := m12_b4_no3_layer_8 v bit join (fun i hi => stable i (hfx i hi))
    change (16 : ℤ) ≤ ((0 : ℤ) * v 0 + ((4 : ℤ) * v 1 + ((4 : ℤ) * v 2 + ((8 : ℤ) * v 3 + ((4 : ℤ) * v 4 + ((8 : ℤ) * v 5 + ((8 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((4 : ℤ) * v 8 + ((8 : ℤ) * v 9 + ((8 : ℤ) * v 10 + ((12 : ℤ) * v 11 + ((8 : ℤ) * v 12 + ((12 : ℤ) * v 13 + ((12 : ℤ) * v 14 + ((16 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma run_uniform_case {m b min0 outMin : ℕ} (F : Finset (Finset (Fin m)))
    (e : Fin b ↪ Fin m) (wi wo W off : ℕ)
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hBF : univ.map e ∈ F)
    (hmin0 : ∀ X ∈ F, X.Nonempty → min0 ≤ X.card)
    (hout : ∀ X ∈ F, ¬ X ⊆ univ.map e → outMin ≤ X.card)
    (hW : b * wi + (m - b) * wo = W)
    (hbm : b < m)
    (hWpos : 0 < W)
    (hfiber : ∀ (k : ℕ), k ≤ m - b → ∀ (D : Finset (Finset (Fin b))),
      (∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) → univ ∈ D → (k = 0 → ∅ ∈ D) →
      (∀ H : Finset (Fin b), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      (k = 0 → ∀ U ∈ D, U.card = 0 ∨ min0 ≤ U.card) →
      (0 < k → ∀ U ∈ D, outMin ≤ k + U.card) →
      (if k = 0 then -(off : ℤ) else if k = m - b then (off : ℤ) else 0) ≤
        ∑ U ∈ D, ((2 * wi : ℕ) * (U.card : ℤ) + (2 * wo : ℕ) * (k : ℤ) - (W : ℤ))) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  let B := (univ : Finset (Fin b)).map e
  let w (i : Fin m) : ℕ := if i ∈ B then wi else wo
  have hw_sum (X : Finset (Fin m)) : (∑ i ∈ X, w i) = wi * (X ∩ B).card + wo * (X \ B).card :=
    weight_sum X B wi wo
  have hBcard : B.card = b := by simp [B]
  have hUcard : (univ \ B).card = m - b := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
  have hWtot : (∑ i : Fin m, w i) = W := by
    have hu := hw_sum univ
    simp only [univ_inter] at hu
    rw [hu, hBcard, hUcard]
    linarith
  apply witness F w (by rwa [hWtot])
  rw [hWtot]
  suffices hnonneg : (0 : ℤ) ≤
      ∑ X ∈ F, ((2 * wi : ℕ) * ((X ∩ B).card : ℤ) + (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ)) by
    have hrewrite : ∀ X : Finset (Fin m),
        ((2 * wi : ℕ) * ((X ∩ B).card : ℤ) + (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ)) =
          2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - (W : ℤ) := by
      intro X
      rw [hw_sum X]
      push_cast
      ring
    simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
    have hcast : ((F.card : ℤ) * (W : ℤ)) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
    exact_mod_cast hcast
  apply reassemble F B _ (off : ℤ)
  intro K hK
  have sub := mem_powerset.mp hK
  obtain ⟨uc, zero, top, small0, smallPos, fix, sums⟩ :=
    slice_support_gen F e K huc hempty huniv hmin0 hout sub
  let D := (univ : Finset (Finset (Fin b))).filter fun U => K ∪ U.map e ∈ F
  have dis : Disjoint K B := by
    apply disjoint_left.mpr
    intro i hi hb
    exact (mem_sdiff.mp (sub hi)).2 hb
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      ((2 * wi : ℕ) * ((X ∩ B).card : ℤ) + (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ))) =
      ∑ U ∈ D, ((2 * wi : ℕ) * (U.card : ℤ) + (2 * wo : ℕ) * (K.card : ℤ) - (W : ℤ)) := by
    rw [sums (fun X => (2 * wi : ℕ) * ((X ∩ B).card : ℤ) + (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ))]
    apply sum_congr rfl
    intro U _
    have hins : (K ∪ U.map e) ∩ B = U.map e := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hxK | hxU, hxB⟩
        · exact (disjoint_left.mp dis hxK hxB).elim
        · exact hxU
      · intro hxU
        exact ⟨Or.inr hxU, map_subset_map.mpr (subset_univ _) hxU⟩
    have houtU : (K ∪ U.map e) \ B = K := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxK | hxU, hxB⟩
        · exact hxK
        · exact (hxB (map_subset_map.mpr (subset_univ _) hxU)).elim
      · intro hxK
        exact ⟨Or.inl hxK, disjoint_left.mp dis hxK⟩
    rw [hins, houtU, card_map]
  rw [eq]
  by_cases hne : D.Nonempty
  · have htopD : univ ∈ D := nonempty_full D hne (fix univ hBF)
    have hk : K.card ≤ m - b := (card_le_card sub).trans_eq hUcard
    have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
    have hi : K = univ \ B ↔ K.card = m - b :=
      ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
    have res := hfiber K.card hk D uc htopD (fun h => zero (lo.mpr h)) fix small0 smallPos
    have offset : (if K = univ \ B then (off : ℤ) else 0) - (if K = ∅ then (off : ℤ) else 0) =
        (if K.card = 0 then -(off : ℤ) else if K.card = m - b then (off : ℤ) else 0) := by
      simp only [hi, lo]
      split_ifs <;> omega
    rw [offset]
    exact res
  · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, if_neg neU]
    split_ifs <;> omega

private lemma run_split3_case {m b min0 outMin : ℕ} (F : Finset (Finset (Fin m)))
    (e : Fin b ↪ Fin m) (δ wr wo W off : ℕ)
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hBF : univ.map e ∈ F)
    (hmin0 : ∀ X ∈ F, X.Nonempty → min0 ≤ X.card)
    (hout : ∀ X ∈ F, ¬ X ⊆ univ.map e → outMin ≤ X.card)
    (hT0card : (univ.filter (fun a : Fin b => (7 : ℕ).testBit a.val)).card = 3)
    (hW : 3 * δ + b * wr + (m - b) * wo = W)
    (hbm : b < m)
    (hWpos : 0 < W)
    (hfiber : ∀ (k : ℕ), k ≤ m - b → ∀ (D : Finset (Finset (Fin b))),
      (∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) → univ ∈ D → (k = 0 → ∅ ∈ D) →
      (∀ H : Finset (Fin b), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      (k = 0 → ∀ U ∈ D, U.card = 0 ∨ min0 ≤ U.card) →
      (0 < k → ∀ U ∈ D, outMin ≤ k + U.card) →
      (if k = 0 then -(off : ℤ) else if k = m - b then (off : ℤ) else 0) ≤
        ∑ U ∈ D, ((2 * δ : ℕ) * ((U ∩ univ.filter (fun a : Fin b => (7 : ℕ).testBit a.val)).card : ℤ) +
          (2 * wr : ℕ) * (U.card : ℤ) + (2 * wo : ℕ) * (k : ℤ) - (W : ℤ))) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  let B := (univ : Finset (Fin b)).map e
  let T₀ := univ.filter (fun a : Fin b => (7 : ℕ).testBit a.val)
  let T := T₀.map e
  have hTB : T ⊆ B := map_subset_map.mpr (subset_univ _)
  let w (i : Fin m) : ℕ := (if i ∈ T then δ else 0) + (if i ∈ B then wr else wo)
  have hw_sum (X : Finset (Fin m)) :
      (∑ i ∈ X, w i) = δ * (X ∩ T).card + wr * (X ∩ B).card + wo * (X \ B).card := by
    dsimp [w]
    rw [sum_add_distrib, weight_sum X T δ 0, weight_sum X B wr wo]
    ring
  have hBcard : B.card = b := by simp [B]
  have hTcard : T.card = 3 := by dsimp [T]; rw [card_map, hT0card]
  have hUcard : (univ \ B).card = m - b := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
  have hWtot : (∑ i : Fin m, w i) = W := by
    have hu := hw_sum univ
    simp only [univ_inter] at hu
    rw [hu, hTcard, hBcard, hUcard]
    linarith
  apply witness F w (by rwa [hWtot])
  rw [hWtot]
  suffices hnonneg : (0 : ℤ) ≤
      ∑ X ∈ F, ((2 * δ : ℕ) * ((X ∩ T).card : ℤ) + (2 * wr : ℕ) * ((X ∩ B).card : ℤ) +
        (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ)) by
    have hrewrite : ∀ X : Finset (Fin m),
        ((2 * δ : ℕ) * ((X ∩ T).card : ℤ) + (2 * wr : ℕ) * ((X ∩ B).card : ℤ) +
          (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ)) =
          2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - (W : ℤ) := by
      intro X
      rw [hw_sum X]
      push_cast
      ring
    simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
    have hcast : ((F.card : ℤ) * (W : ℤ)) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
    exact_mod_cast hcast
  apply reassemble F B _ (off : ℤ)
  intro K hK
  have sub := mem_powerset.mp hK
  obtain ⟨uc, zero, top, small0, smallPos, fix, sums⟩ :=
    slice_support_gen F e K huc hempty huniv hmin0 hout sub
  let D := (univ : Finset (Finset (Fin b))).filter fun U => K ∪ U.map e ∈ F
  have dis : Disjoint K B := by
    apply disjoint_left.mpr
    intro i hi hb
    exact (mem_sdiff.mp (sub hi)).2 hb
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      ((2 * δ : ℕ) * ((X ∩ T).card : ℤ) + (2 * wr : ℕ) * ((X ∩ B).card : ℤ) +
        (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ))) =
      ∑ U ∈ D, ((2 * δ : ℕ) * ((U ∩ T₀).card : ℤ) + (2 * wr : ℕ) * (U.card : ℤ) +
        (2 * wo : ℕ) * (K.card : ℤ) - (W : ℤ)) := by
    rw [sums (fun X => (2 * δ : ℕ) * ((X ∩ T).card : ℤ) + (2 * wr : ℕ) * ((X ∩ B).card : ℤ) +
      (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ))]
    apply sum_congr rfl
    intro U _
    have hinsB : (K ∪ U.map e) ∩ B = U.map e := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hxK | hxU, hxB⟩
        · exact (disjoint_left.mp dis hxK hxB).elim
        · exact hxU
      · intro hxU
        exact ⟨Or.inr hxU, map_subset_map.mpr (subset_univ _) hxU⟩
    have hinsT : (K ∪ U.map e) ∩ T = (U ∩ T₀).map e := by
      have h1 : (K ∪ U.map e) ∩ T = ((K ∪ U.map e) ∩ B) ∩ T := by
        rw [inter_assoc, inter_eq_right.mpr hTB]
      rw [h1, hinsB]
      dsimp [T]
      ext x
      simp only [mem_inter, mem_map]
      constructor
      · rintro ⟨⟨a, haU, rfl⟩, ⟨b, hbT, hab⟩⟩
        rw [e.injective hab] at hbT
        exact ⟨a, ⟨haU, hbT⟩, rfl⟩
      · rintro ⟨a, ⟨haU, haT⟩, rfl⟩
        exact ⟨⟨a, haU, rfl⟩, ⟨a, haT, rfl⟩⟩
    have houtU : (K ∪ U.map e) \ B = K := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxK | hxU, hxB⟩
        · exact hxK
        · exact (hxB (map_subset_map.mpr (subset_univ _) hxU)).elim
      · intro hxK
        exact ⟨Or.inl hxK, disjoint_left.mp dis hxK⟩
    rw [hinsT, hinsB, houtU, card_map, card_map]
  rw [eq]
  by_cases hne : D.Nonempty
  · have htopD : univ ∈ D := nonempty_full D hne (fix univ hBF)
    have hk : K.card ≤ m - b := (card_le_card sub).trans_eq hUcard
    have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
    have hi : K = univ \ B ↔ K.card = m - b :=
      ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
    have res := hfiber K.card hk D uc htopD (fun h => zero (lo.mpr h)) fix small0 smallPos
    have offset : (if K = univ \ B then (off : ℤ) else 0) - (if K = ∅ then (off : ℤ) else 0) =
        (if K.card = 0 then -(off : ℤ) else if K.card = m - b then (off : ℤ) else 0) := by
      simp only [hi, lo]
      split_ifs <;> omega
    rw [offset]
    exact res
  · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, if_neg neU]
    split_ifs <;> omega

private lemma prove_m10_eq5 (F : Finset (Finset (Fin 10)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hsup : ((F.filter (fun A => A.card = 3)).biUnion id).card = 5) :
    ∃ i : Fin 10, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  let G := F.filter (fun A => A.card = 3)
  let B := G.biUnion id
  change B.card = 5 at hsup
  have hGne : G.Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    dsimp [B] at hsup
    rw [hno] at hsup
    simp at hsup
  have hBF : B ∈ F := biUnion_mem huc (filter_subset _ _) hGne
  have hout : ∀ X ∈ F, ¬ X ⊆ B → 4 ≤ X.card := by
    intro X hXF hnot
    have hXne : X.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      exact hnot (hno ▸ empty_subset B)
    have h3 := hmin3 X hXF hXne
    have hne3 : X.card ≠ 3 := fun hc3 =>
      hnot (fun x hx => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hXF, hc3⟩, hx⟩)
    omega
  by_cases hmeet1 : ∃ S₁ ∈ G, ∃ S₂ ∈ G, (S₁ ∩ S₂).card = 1
  · obtain ⟨S₁, hS₁G, S₂, hS₂G, hinter1⟩ := hmeet1
    have hS₁B : S₁ ⊆ B := fun x hx => mem_biUnion.mpr ⟨S₁, hS₁G, hx⟩
    have hS₂B : S₂ ⊆ B := fun x hx => mem_biUnion.mpr ⟨S₂, hS₂G, hx⟩
    obtain ⟨e, heB, he7, he25⟩ := pair3_meet1_in_5_coords S₁ S₂ B hS₁B hS₂B
      (mem_filter.mp hS₁G).2 (mem_filter.mp hS₂G).2 hsup hinter1
    exact run_uniform_case (min0 := 3) (outMin := 4) F e 3 1 20 14 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD fix sm0 smP => by
        simpa using fiber_m10_b5_case1 k hk D uc topD zD
          (fix _ (he7.symm ▸ (mem_filter.mp hS₁G).1))
          (fix _ (he25.symm ▸ (mem_filter.mp hS₂G).1)) sm0 smP)
  · obtain ⟨S₁, hS₁G⟩ := hGne
    have hS₁B : S₁ ⊆ B := fun x hx => mem_biUnion.mpr ⟨S₁, hS₁G, hx⟩
    have hS₁3 : S₁.card = 3 := (mem_filter.mp hS₁G).2
    have hnot1 : ¬ B ⊆ S₁ := fun h => by
      have := card_le_card h; omega
    obtain ⟨v, hvB, hvS₁⟩ := not_subset.mp hnot1
    obtain ⟨S₂, hS₂G, hvS₂⟩ := mem_biUnion.mp hvB
    change v ∈ S₂ at hvS₂
    have hS₂B : S₂ ⊆ B := fun x hx => mem_biUnion.mpr ⟨S₂, hS₂G, hx⟩
    have hS₂3 : S₂.card = 3 := (mem_filter.mp hS₂G).2
    have hinter2_12 : (S₁ ∩ S₂).card = 2 := by
      have hcu := card_union_add_card_inter S₁ S₂
      have hub : (S₁ ∪ S₂).card ≤ 5 := hsup ▸ card_le_card (union_subset hS₁B hS₂B)
      have hlt3 : (S₁ ∩ S₂).card < 3 := by
        have hsub : S₁ ∩ S₂ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_right, fun heq => hvS₁ (mem_inter.mp (by rwa [heq])).1⟩
        exact hS₂3 ▸ card_lt_card hsub
      have hne1 : (S₁ ∩ S₂).card ≠ 1 := fun h1 => hmeet1 ⟨S₁, hS₁G, S₂, hS₂G, h1⟩
      omega
    let C := S₁ ∩ S₂
    have hC2 : C.card = 2 := hinter2_12
    have hu12_card : (S₁ ∪ S₂).card = 4 := by
      have hcu := card_union_add_card_inter S₁ S₂
      change (S₁ ∪ S₂).card + C.card = S₁.card + S₂.card at hcu
      omega
    have hnot2 : ¬ B ⊆ S₁ ∪ S₂ := fun h => by
      have := card_le_card h; omega
    obtain ⟨y, hyB, hy12⟩ := not_subset.mp hnot2
    have hyS₁ : y ∉ S₁ := fun h => hy12 (mem_union_left _ h)
    have hyS₂ : y ∉ S₂ := fun h => hy12 (mem_union_right _ h)
    obtain ⟨S₃, hS₃G, hyS₃⟩ := mem_biUnion.mp hyB
    change y ∈ S₃ at hyS₃
    have hS₃B : S₃ ⊆ B := fun x hx => mem_biUnion.mpr ⟨S₃, hS₃G, hx⟩
    have hS₃3 : S₃.card = 3 := (mem_filter.mp hS₃G).2
    have hinter2_13 : (S₁ ∩ S₃).card = 2 := by
      have hcu := card_union_add_card_inter S₁ S₃
      have hub : (S₁ ∪ S₃).card ≤ 5 := hsup ▸ card_le_card (union_subset hS₁B hS₃B)
      have hlt3 : (S₁ ∩ S₃).card < 3 := by
        have hsub : S₁ ∩ S₃ ⊂ S₃ := Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_right, fun heq => hyS₁ (mem_inter.mp (by rwa [heq])).1⟩
        exact hS₃3 ▸ card_lt_card hsub
      have hne1 : (S₁ ∩ S₃).card ≠ 1 := fun h1 => hmeet1 ⟨S₁, hS₁G, S₃, hS₃G, h1⟩
      omega
    have hinter2_23 : (S₂ ∩ S₃).card = 2 := by
      have hcu := card_union_add_card_inter S₂ S₃
      have hub : (S₂ ∪ S₃).card ≤ 5 := hsup ▸ card_le_card (union_subset hS₂B hS₃B)
      have hlt3 : (S₂ ∩ S₃).card < 3 := by
        have hsub : S₂ ∩ S₃ ⊂ S₃ := Finset.ssubset_iff_subset_ne.mpr
          ⟨inter_subset_right, fun heq => hyS₂ (mem_inter.mp (by rwa [heq])).1⟩
        exact hS₃3 ▸ card_lt_card hsub
      have hne1 : (S₂ ∩ S₃).card ≠ 1 := fun h1 => hmeet1 ⟨S₂, hS₂G, S₃, hS₃G, h1⟩
      omega
    have her3 : (S₃.erase y).card = 2 := by rw [card_erase_of_mem hyS₃, hS₃3]
    have heq13 : S₁ ∩ S₃ = S₃.erase y := eq_of_subset_of_card_le
      (subset_erase.mpr ⟨inter_subset_right, fun h => hyS₁ (mem_inter.mp h).1⟩) (by omega)
    have heq23 : S₂ ∩ S₃ = S₃.erase y := eq_of_subset_of_card_le
      (subset_erase.mpr ⟨inter_subset_right, fun h => hyS₂ (mem_inter.mp h).1⟩) (by omega)
    have hCeq : S₃.erase y = C := eq_of_subset_of_card_le
      (subset_inter (heq13 ▸ inter_subset_left) (heq23 ▸ inter_subset_left))
      (by omega)
    have hS₃eq : insert y C = S₃ := by rw [← hCeq, insert_erase hyS₃]
    have hS₁sdiff : (S₁ \ C).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_left, hS₁3, hinter2_12]
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hS₁sdiff
    have hu_mem : u ∈ S₁ \ C := hu_eq ▸ mem_singleton_self u
    obtain ⟨huS₁, huC⟩ := mem_sdiff.mp hu_mem
    have hS₁eq : insert u C = S₁ := by
      have h1 : C ∪ (S₁ \ C) = S₁ := union_sdiff_of_subset inter_subset_left
      rw [hu_eq, union_comm] at h1
      simpa using h1
    have hS₂sdiff : (S₂ \ C).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_right, hS₂3, hinter2_12]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hS₂sdiff
    have hw_mem : w ∈ S₂ \ C := hw_eq ▸ mem_singleton_self w
    obtain ⟨hwS₂, hwC⟩ := mem_sdiff.mp hw_mem
    have hS₂eq : insert w C = S₂ := by
      have h1 : C ∪ (S₂ \ C) = S₂ := union_sdiff_of_subset inter_subset_right
      rw [hw_eq, union_comm] at h1
      simpa using h1
    have hyC : y ∉ C := fun h => hyS₁ (mem_inter.mp h).1
    have huw : u ≠ w := fun h => huC (mem_inter.mpr ⟨huS₁, h ▸ hwS₂⟩)
    have huy : u ≠ y := fun h => hyS₁ (h ▸ huS₁)
    have hwy : w ≠ y := fun h => hyS₂ (h ▸ hwS₂)
    obtain ⟨e, heB, he7, he11, he19⟩ := sunflower3_in_5_coords C B u w y
      hinter2_12 huC hwC hyC huw huy hwy (inter_subset_left.trans hS₁B)
      (hS₁B huS₁) (hS₂B hwS₂) hyB hsup
    rw [hS₁eq] at he7
    rw [hS₂eq] at he11
    rw [hS₃eq] at he19
    exact run_uniform_case (min0 := 3) (outMin := 4) F e 3 1 20 14 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD fix sm0 smP => by
        simpa using fiber_m10_b5_case2 k hk D uc topD zD
          (fix _ (he7.symm ▸ (mem_filter.mp hS₁G).1))
          (fix _ (he11.symm ▸ (mem_filter.mp hS₂G).1))
          (fix _ (he19.symm ▸ (mem_filter.mp hS₃G).1)) sm0 smP)

private lemma prove_m11_eq5 (F : Finset (Finset (Fin 11)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hsup : ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card = 5) :
    ∃ i : Fin 11, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  let G := F.filter (fun A => A.card = 3 ∨ A.card = 4)
  let B := G.biUnion id
  change B.card = 5 at hsup
  have hGne : G.Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    dsimp [B] at hsup
    rw [hno] at hsup
    simp at hsup
  have hBF : B ∈ F := biUnion_mem huc (filter_subset _ _) hGne
  have hout : ∀ X ∈ F, ¬ X ⊆ B → 5 ≤ X.card := by
    intro X hXF hnot
    have hXne : X.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      exact hnot (hno ▸ empty_subset B)
    have h3 := hmin3 X hXF hXne
    have hne34 : ¬ (X.card = 3 ∨ X.card = 4) := fun hc34 =>
      hnot (fun x hx => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hXF, hc34⟩, hx⟩)
    omega
  by_cases h3 : ∃ T ∈ F, T.card = 3
  · obtain ⟨T, hTF, hT3⟩ := h3
    have hTB : T ⊆ B := fun x hx =>
      mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, Or.inl hT3⟩, hx⟩
    obtain ⟨e, heB, heT⟩ := sub3_in_5_coords T B hTB hT3 hsup
    exact run_split3_case (min0 := 3) (outMin := 5) F e 1 3 1 24 18 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by decide +kernel) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD fix sm0 smP => by
        simpa using fiber_m11_b5_has3 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
  · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
      intro A hAF hAne
      have h3le := hmin3 A hAF hAne
      have hne3 : A.card ≠ 3 := fun hc => h3 ⟨A, hAF, hc⟩
      omega
    obtain ⟨S, hSG⟩ := hGne
    obtain ⟨hSF, hS34⟩ := mem_filter.mp hSG
    have hS4 : S.card = 4 := by
      rcases hS34 with h3c | h4c
      · exact (h3 ⟨S, hSF, h3c⟩).elim
      · exact h4c
    have hSB : S ⊆ B := fun x hx => mem_biUnion.mpr ⟨S, hSG, hx⟩
    obtain ⟨e, heB, heS⟩ := sub4_in_5_coords S B hSB hS4 hsup
    exact run_uniform_case (min0 := 4) (outMin := 5) F e 2 1 16 14 hempty huniv huc
      (heB.symm ▸ hBF) hmin4 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD fix sm0 smP => by
        simpa using fiber_m11_b5_no3 k hk D uc topD zD (fix _ (heS.symm ▸ hSF)) sm0 smP)

private lemma prove_m12_le4 (F : Finset (Finset (Fin 12)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h345ex : ∃ S ∈ F, S.card = 3 ∨ S.card = 4 ∨ S.card = 5)
    (hsup : ((F.filter (fun A => A.card = 3 ∨ A.card = 4 ∨ A.card = 5)).biUnion id).card ≤ 4) :
    ∃ i : Fin 12, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨S, hSF, hS345⟩ := h345ex
  let G := F.filter (fun A => A.card = 3 ∨ A.card = 4 ∨ A.card = 5)
  let B := G.biUnion id
  have hSG : S ∈ G := mem_filter.mpr ⟨hSF, hS345⟩
  have hSB : S ⊆ B := fun x hx => mem_biUnion.mpr ⟨S, hSG, hx⟩
  have hBF : B ∈ F := biUnion_mem huc (filter_subset _ _) ⟨S, hSG⟩
  have hBge3 : 3 ≤ B.card := by
    have hSc : 3 ≤ S.card := by rcases hS345 with h | h | h <;> omega
    exact hSc.trans (card_le_card hSB)
  have hout : ∀ X ∈ F, ¬ X ⊆ B → 6 ≤ X.card := by
    intro X hXF hnot
    have hXne : X.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      exact hnot (hno ▸ empty_subset B)
    have h3 := hmin3 X hXF hXne
    have hne345 : ¬ (X.card = 3 ∨ X.card = 4 ∨ X.card = 5) := fun hc =>
      hnot (fun x hx => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hXF, hc⟩, hx⟩)
    omega
  change B.card ≤ 4 at hsup
  rcases (show B.card = 3 ∨ B.card = 4 by omega) with hB3 | hB4
  · obtain ⟨e, heB⟩ := coordinates B hB3
    exact run_uniform_case (min0 := 3) (outMin := 6) F e 3 1 18 18 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD _ sm0 smP => by
        simpa using fiber_m12_b3 k hk D uc topD zD sm0 smP)
  · by_cases h3 : ∃ T ∈ F, T.card = 3
    · obtain ⟨T, hTF, hT3⟩ := h3
      have hTB : T ⊆ B := fun x hx =>
        mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, Or.inl hT3⟩, hx⟩
      obtain ⟨e, heB, heT⟩ := sub3_in_4_coords T B hTB hT3 hB4
      exact run_split3_case (min0 := 3) (outMin := 6) F e 2 2 1 22 20 hempty huniv huc
        (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by decide +kernel) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD fix sm0 smP => by
          simpa using fiber_m12_b4_has3 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
    · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
        intro A hAF hAne
        have h3le := hmin3 A hAF hAne
        have hne3 : A.card ≠ 3 := fun hc => h3 ⟨A, hAF, hc⟩
        omega
      obtain ⟨e, heB⟩ := coordinates B hB4
      exact run_uniform_case (min0 := 4) (outMin := 6) F e 2 1 16 16 hempty huniv huc
        (heB.symm ▸ hBF) hmin4 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD _ sm0 smP => by
          simpa using fiber_m12_b4_no3 k hk D uc topD zD sm0 smP)

lemma prove_h2 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro m
  by_cases hm10 : m = 10
  · subst hm10
    intro F hempty huniv huc hmin3 hcases
    rcases hcases with ⟨_, hsup⟩ | ⟨hbad, _⟩ | ⟨hbad, _, _⟩
    · exact prove_m10_eq5 F hempty huniv huc hmin3 hsup
    · omega
    · omega
  by_cases hm11 : m = 11
  · subst hm11
    intro F hempty huniv huc hmin3 hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨_, hsup⟩ | ⟨hbad, _, _⟩
    · omega
    · exact prove_m11_eq5 F hempty huniv huc hmin3 hsup
    · omega
  by_cases hm12 : m = 12
  · subst hm12
    intro F hempty huniv huc hmin3 hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, h345ex, hsup⟩
    · omega
    · omega
    · exact prove_m12_le4 F hempty huniv huc hmin3 h345ex hsup
  intro F _ _ _ _ hcases
  rcases hcases with ⟨heq10, _⟩ | ⟨heq11, _⟩ | ⟨heq12, _, _⟩
  · exact (hm10 heq10).elim
  · exact (hm11 heq11).elim
  · exact (hm12 heq12).elim

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2.prove_h2
