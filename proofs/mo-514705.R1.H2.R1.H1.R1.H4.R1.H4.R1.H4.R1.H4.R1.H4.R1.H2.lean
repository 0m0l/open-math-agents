import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Small-generator union-support elimination on twelve and thirteen elements
(mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2).

* On Fin 12, if the union B of all members of size 3, 4, or 5 has cardinality 5, assigning weights
  (5, 3, 1) when a 3-element member exists, weights (3, 2, 1) when no 3-element member exists and a
  4-element member exists, and uniform weights (2, 1) when B is the unique small member yields
  nonnegative fiberwise excess.
* On Fin 13, if the union B of all members of size 3, 4, 5, or 6 is nonempty and has cardinality at
  most 5, explicit two- and three-tier positive integer weights supported on B and univ \ B yield
  nonnegative fiberwise excess across B.card in {3, 4, 5}.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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

private lemma m12_b5_has3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,31] : List ℕ), v i = 1) :
    (-21 : ℤ) ≤ (-28 : ℤ) * v 0 + (-18 : ℤ) * v 1 + (-18 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-18 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-22 : ℤ) * v 8 + (-12 : ℤ) * v 9 + (-12 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-12 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-22 : ℤ) * v 16 + (-12 : ℤ) * v 17 + (-12 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-12 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-16 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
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
  have hrow13 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow14 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow15 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow16 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow18 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow22 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow23 : v 11 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 11)
  have hrow24 : v 13 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 13)
  have hrow25 : v 14 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 14)
  have hrow26 : v 19 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 19)
  have hrow27 : v 21 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 21)
  have hrow28 : v 22 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 22)
  have hrow29 : v 25 + v 26 - v 27 ≤ 1 := _join 25 26
  have hrow30 : v 25 + v 28 - v 29 ≤ 1 := _join 25 28
  have hrow31 : v 26 + v 28 - v 30 ≤ 1 := _join 26 28
  by_contra! hfail
  have bad : (-28 : ℤ) * v 0 + (-18 : ℤ) * v 1 + (-18 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-18 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-22 : ℤ) * v 8 + (-12 : ℤ) * v 9 + (-12 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-12 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-22 : ℤ) * v 16 + (-12 : ℤ) * v 17 + (-12 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-12 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-16 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-22 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 28 * (high 0) + 18 * hrow1 + 18 * hrow2 + 8 * hrow3 + 18 * hrow4 + 8 * hrow5 + 8 * hrow6 + 2 * hrow7 + 22 * hrow8 + 12 * hrow9 + 12 * hrow10 + 12 * hrow11 + 2 * (low 15) + 22 * hrow13 + 12 * hrow14 + 12 * hrow15 + 12 * hrow16 + 2 * (low 23) + 16 * hrow18 + (low 27) + (low 29) + (low 30) + 14 * hrow22 + 2 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * hrow27 + 2 * hrow28 + 3 * hrow29 + 3 * hrow30 + 3 * hrow31
  omega

private lemma m12_b5_has3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-26 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-20 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-20 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-14 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (6 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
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
  have bad : (-26 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-20 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-20 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-14 : ℤ) * v 24 + (-4 : ℤ) * v 25 + (-4 : ℤ) * v 26 + (6 : ℤ) * v 27 + (-4 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination bad + 26 * hrow0 + 16 * hrow1 + 16 * hrow2 + 6 * hrow3 + 16 * hrow4 + 6 * hrow5 + 6 * hrow6 + 4 * (low 7) + 20 * hrow8 + 10 * hrow9 + 10 * hrow10 + 10 * hrow11 + 10 * (low 15) + 20 * hrow13 + 10 * hrow14 + 10 * hrow15 + 10 * hrow16 + 10 * (low 23) + 14 * hrow18 + 4 * hrow19 + 4 * hrow20 + 6 * (low 27) + 4 * hrow22 + 6 * (low 29) + 6 * (low 30) + 16 * hrow25
  omega

private lemma m12_b5_has3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-24 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (12 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (18 : ℤ) * v 31 := by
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
  have hrow25 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow26 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow28 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-24 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (12 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (18 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-19 : ℤ) := by
    linear_combination bad + 24 * hrow0 + 14 * hrow1 + 14 * hrow2 + 4 * hrow3 + 14 * hrow4 + 4 * hrow5 + 4 * hrow6 + 6 * (low 7) + 18 * hrow8 + 8 * hrow9 + 8 * hrow10 + 2 * (low 11) + 8 * hrow12 + 2 * (low 13) + 2 * (low 14) + 12 * (low 15) + 18 * hrow16 + 8 * hrow17 + 8 * hrow18 + 2 * (low 19) + 8 * hrow20 + 2 * (low 21) + 2 * (low 22) + 12 * (low 23) + 12 * hrow24 + 2 * hrow25 + 2 * hrow26 + 8 * (low 27) + 2 * hrow28 + 8 * (low 29) + 8 * (low 30) + 18 * hrow31
  omega

private lemma m12_b5_has3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-22 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-16 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (14 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (10 : ℤ) * v 27 + (0 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (20 : ℤ) * v 31 := by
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
  have bad : (-22 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-16 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (14 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (10 : ℤ) * v 27 + (0 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (20 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-21 : ℤ) := by
    linear_combination bad + 22 * hrow0 + 12 * hrow1 + 12 * hrow2 + 2 * hrow3 + 12 * hrow4 + 2 * hrow5 + 2 * hrow6 + 8 * (low 7) + 16 * hrow8 + 6 * hrow9 + 6 * hrow10 + 4 * (low 11) + 6 * hrow12 + 4 * (low 13) + 4 * (low 14) + 14 * (low 15) + 16 * hrow16 + 6 * hrow17 + 6 * hrow18 + 4 * (low 19) + 6 * hrow20 + 4 * (low 21) + 4 * (low 22) + 14 * (low 23) + 10 * hrow24 + 10 * (low 27) + 10 * (low 29) + 10 * (low 30) + 20 * hrow28
  omega

private lemma m12_b5_has3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-20 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (6 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (16 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (12 : ℤ) * v 27 + (2 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (22 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow19 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow20 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 9)
  have hrow21 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 10)
  have hrow22 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 12)
  have hrow23 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow24 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow25 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  have hrow26 : v 10 + v 24 - v 26 ≤ 1 := _join 10 24
  have hrow27 : v 12 + v 24 - v 28 ≤ 1 := _join 12 24
  have hrow28 : v 17 + v 24 - v 25 ≤ 1 := _join 17 24
  by_contra! hfail
  have bad : (-20 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (6 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (16 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (12 : ℤ) * v 27 + (2 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (22 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 20 * hrow0 + 10 * hrow1 + 10 * hrow2 + 10 * hrow3 + 10 * (low 7) + 14 * hrow5 + 6 * (low 11) + 6 * (low 13) + 6 * (low 14) + 8 * (low 15) + 14 * hrow10 + 6 * (low 19) + 6 * (low 21) + 6 * (low 22) + 6 * (low 23) + 2 * (high 24) + 12 * (low 27) + 12 * (low 29) + 12 * (low 30) + 22 * hrow19 + 4 * hrow20 + 2 * hrow21 + 2 * hrow22 + 2 * hrow23 + 4 * hrow24 + 4 * hrow25 + 2 * hrow26 + 2 * hrow27 + 2 * hrow28
  omega

private lemma m12_b5_has3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (18 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (14 : ℤ) * v 27 + (4 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (24 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow14 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow15 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow16 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow17 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  have hrow18 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow19 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 9)
  have hrow20 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 10)
  have hrow21 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 12)
  have hrow22 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow23 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow24 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow25 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  have hrow26 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow27 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow28 : v 1 + v 24 - v 25 ≤ 1 := _join 1 24
  have hrow29 : v 2 + v 24 - v 26 ≤ 1 := _join 2 24
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (18 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (14 : ℤ) * v 27 + (4 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (24 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-16 : ℤ) := by
    linear_combination bad + 18 * hrow0 + (low 3) + 2 * (low 6) + 8 * (low 11) + 8 * (low 13) + 8 * (low 14) + 8 * (low 19) + 8 * (low 21) + 8 * (low 22) + 2 * (low 26) + 14 * (low 27) + 4 * (low 28) + 14 * (low 29) + 14 * (low 30) + 24 * hrow14 + hrow15 + 5 * hrow16 + 6 * hrow17 + 12 * hrow18 + 2 * hrow19 + 2 * hrow20 + 2 * hrow21 + 12 * hrow22 + 2 * hrow23 + 2 * hrow24 + 2 * hrow25 + hrow26 + 2 * hrow27 + 4 * hrow28 + 2 * hrow29
  omega

private lemma m12_b5_has3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (10 : ℤ) * v 11 + (0 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (20 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (10 : ℤ) * v 19 + (0 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (20 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (16 : ℤ) * v 27 + (6 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (26 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow17 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow18 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow19 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow20 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow21 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow22 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow23 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow24 : v 2 + v 24 - v 26 ≤ 1 := _join 2 24
  have hrow25 : v 4 + v 24 - v 28 ≤ 1 := _join 4 24
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (10 : ℤ) * v 11 + (0 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (20 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (10 : ℤ) * v 19 + (0 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (20 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (16 : ℤ) * v 27 + (6 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (26 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-14 : ℤ) := by
    linear_combination bad + 2 * (high 0) + 2 * (low 5) + 3 * (low 6) + 10 * (low 11) + 10 * (low 13) + 10 * (low 14) + 10 * (low 15) + 10 * (low 19) + 10 * (low 21) + 10 * (low 22) + 10 * (low 23) + 6 * (low 25) + 5 * (low 26) + 16 * (low 27) + 3 * (low 28) + 16 * (low 29) + 16 * (low 30) + 26 * hrow17 + 14 * hrow18 + 10 * hrow19 + 10 * hrow20 + 4 * hrow21 + 2 * hrow22 + hrow23 + hrow24 + 3 * hrow25
  omega

private lemma m12_b5_has3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (21 : ℤ) ≤ (-14 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (12 : ℤ) * v 11 + (2 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (22 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (12 : ℤ) * v 19 + (2 : ℤ) * v 20 + (12 : ℤ) * v 21 + (12 : ℤ) * v 22 + (22 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (18 : ℤ) * v 27 + (8 : ℤ) * v 28 + (18 : ℤ) * v 29 + (18 : ℤ) * v 30 + (28 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow23 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow24 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow25 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow26 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow27 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow28 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow29 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow30 : v 4 + v 24 - v 28 ≤ 1 := _join 4 24
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (12 : ℤ) * v 11 + (2 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (22 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (12 : ℤ) * v 19 + (2 : ℤ) * v 20 + (12 : ℤ) * v 21 + (12 : ℤ) * v 22 + (22 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (18 : ℤ) * v 27 + (8 : ℤ) * v 28 + (18 : ℤ) * v 29 + (18 : ℤ) * v 30 + (28 : ℤ) * v 31 ≤ (20 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-2 : ℤ) := by
    linear_combination bad + 4 * (low 3) + 4 * (low 5) + 6 * (low 6) + 2 * (low 9) + 2 * (low 10) + 12 * (low 11) + 2 * (low 12) + 12 * (low 13) + 12 * (low 14) + 14 * (low 15) + 2 * (low 17) + 2 * (low 18) + 12 * (low 19) + 2 * (low 20) + 12 * (low 21) + 12 * (low 22) + 14 * (low 23) + 8 * (low 25) + 8 * (low 26) + 18 * (low 27) + 6 * (low 28) + 18 * (low 29) + 18 * (low 30) + 28 * hrow23 + 14 * hrow24 + 2 * hrow25 + 8 * hrow26 + 8 * hrow27 + 2 * hrow28 + 2 * hrow29 + 2 * hrow30
  omega

private lemma fiber_m12_b5_has3 (k : ℕ) (hk : k ≤ 7) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 6 ≤ k + U.card) :
    (if k = 0 then -21 else if k = 7 then 21 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * ((U ∩ univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).card : ℤ) + 6 * (U.card : ℤ) + 2 * (k : ℤ) - 28) := by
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
      rcases h with hi | ⟨hk0, hi0 | his⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
      · exact his ▸ h7D hk0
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
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hsub : ∀ i ∈ List.range 32, ((d i ∩ univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (4 * ((d i ∩ univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).card : ℤ) + 6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 28) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) + 6 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 28) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi, hsub i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have hfx : ∀ i ∈ ([0,7,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_0 v bit join force7 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-21 : ℤ) ≤ ((-28 : ℤ) * v 0 + ((-18 : ℤ) * v 1 + ((-18 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-18 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-22 : ℤ) * v 8 + ((-12 : ℤ) * v 9 + ((-12 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-12 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-22 : ℤ) * v 16 + ((-12 : ℤ) * v 17 + ((-12 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-12 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-16 : ℤ) * v 24 + ((-6 : ℤ) * v 25 + ((-6 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((-6 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 1 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_1 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-26 : ℤ) * v 0 + ((-16 : ℤ) * v 1 + ((-16 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-16 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-20 : ℤ) * v 8 + ((-10 : ℤ) * v 9 + ((-10 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-10 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-20 : ℤ) * v 16 + ((-10 : ℤ) * v 17 + ((-10 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-10 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-14 : ℤ) * v 24 + ((-4 : ℤ) * v 25 + ((-4 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((-4 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 2 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_2 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-24 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-18 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((-18 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((-12 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((18 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 3 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_3 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-22 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-16 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((14 : ℤ) * v 15 + ((-16 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((14 : ℤ) * v 23 + ((-10 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((20 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 4 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_4 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-20 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((16 : ℤ) * v 15 + ((-14 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((16 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((22 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 5 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_5 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((18 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((18 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((14 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((14 : ℤ) * v 29 + ((14 : ℤ) * v 30 + ((24 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_6 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((14 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((20 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((10 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((10 : ℤ) * v 21 + ((10 : ℤ) * v 22 + ((20 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((16 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((16 : ℤ) * v 29 + ((16 : ℤ) * v 30 + ((26 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m12_b5_has3_layer_7 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (21 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((16 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((12 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((12 : ℤ) * v 13 + ((12 : ℤ) * v 14 + ((22 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((12 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((12 : ℤ) * v 21 + ((12 : ℤ) * v 22 + ((22 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((18 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((18 : ℤ) * v 29 + ((18 : ℤ) * v 30 + ((28 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m12_b5_has4_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15,31] : List ℕ), v i = 1) :
    (-11 : ℤ) ≤ (-21 : ℤ) * v 0 + (-15 : ℤ) * v 1 + (-15 : ℤ) * v 2 + (-9 : ℤ) * v 3 + (-15 : ℤ) * v 4 + (-9 : ℤ) * v 5 + (-9 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-15 : ℤ) * v 8 + (-9 : ℤ) * v 9 + (-9 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-17 : ℤ) * v 16 + (-11 : ℤ) * v 17 + (-11 : ℤ) * v 18 + (-5 : ℤ) * v 19 + (-11 : ℤ) * v 20 + (-5 : ℤ) * v 21 + (-5 : ℤ) * v 22 + (1 : ℤ) * v 23 + (-11 : ℤ) * v 24 + (-5 : ℤ) * v 25 + (-5 : ℤ) * v 26 + (1 : ℤ) * v 27 + (-5 : ℤ) * v 28 + (1 : ℤ) * v 29 + (1 : ℤ) * v 30 + (7 : ℤ) * v 31 := by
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
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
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
  have bad : (-21 : ℤ) * v 0 + (-15 : ℤ) * v 1 + (-15 : ℤ) * v 2 + (-9 : ℤ) * v 3 + (-15 : ℤ) * v 4 + (-9 : ℤ) * v 5 + (-9 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-15 : ℤ) * v 8 + (-9 : ℤ) * v 9 + (-9 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-17 : ℤ) * v 16 + (-11 : ℤ) * v 17 + (-11 : ℤ) * v 18 + (-5 : ℤ) * v 19 + (-11 : ℤ) * v 20 + (-5 : ℤ) * v 21 + (-5 : ℤ) * v 22 + (1 : ℤ) * v 23 + (-11 : ℤ) * v 24 + (-5 : ℤ) * v 25 + (-5 : ℤ) * v 26 + (1 : ℤ) * v 27 + (-5 : ℤ) * v 28 + (1 : ℤ) * v 29 + (1 : ℤ) * v 30 + (7 : ℤ) * v 31 ≤ (-12 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 21 * (high 0) + 15 * hrow1 + 15 * hrow2 + 9 * hrow3 + 15 * hrow4 + 9 * hrow5 + 9 * hrow6 + 3 * hrow7 + 15 * hrow8 + 9 * hrow9 + 9 * hrow10 + 3 * hrow11 + 9 * hrow12 + 3 * hrow13 + 3 * hrow14 + 3 * hrow15 + 17 * hrow16 + 11 * hrow17 + 11 * hrow18 + 5 * hrow19 + 11 * hrow20 + 5 * hrow21 + 5 * hrow22 + (low 23) + 11 * hrow24 + 5 * hrow25 + 5 * hrow26 + (low 27) + 5 * hrow28 + (low 29) + (low 30) + 7 * hrow31
  omega

private lemma m12_b5_has4_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-19 : ℤ) * v 0 + (-13 : ℤ) * v 1 + (-13 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-15 : ℤ) * v 16 + (-9 : ℤ) * v 17 + (-9 : ℤ) * v 18 + (-3 : ℤ) * v 19 + (-9 : ℤ) * v 20 + (-3 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-9 : ℤ) * v 24 + (-3 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (9 : ℤ) * v 31 := by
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
  have bad : (-19 : ℤ) * v 0 + (-13 : ℤ) * v 1 + (-13 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-15 : ℤ) * v 16 + (-9 : ℤ) * v 17 + (-9 : ℤ) * v 18 + (-3 : ℤ) * v 19 + (-9 : ℤ) * v 20 + (-3 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-9 : ℤ) * v 24 + (-3 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (9 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 19 * hrow0 + 13 * hrow1 + 13 * hrow2 + 7 * hrow3 + 13 * hrow4 + 7 * hrow5 + 7 * hrow6 + hrow7 + 13 * hrow8 + 7 * hrow9 + 7 * hrow10 + hrow11 + 7 * hrow12 + hrow13 + hrow14 + 5 * (low 15) + 15 * hrow16 + 9 * hrow17 + 9 * hrow18 + 3 * hrow19 + 9 * hrow20 + 3 * hrow21 + 3 * hrow22 + 3 * (low 23) + 9 * hrow24 + 3 * hrow25 + 3 * hrow26 + 3 * (low 27) + 3 * hrow28 + 3 * (low 29) + 3 * (low 30) + 9 * hrow31
  omega

private lemma m12_b5_has4_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-17 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-13 : ℤ) * v 16 + (-7 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (11 : ℤ) * v 31 := by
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
  have bad : (-17 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-13 : ℤ) * v 16 + (-7 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (11 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-12 : ℤ) := by
    linear_combination bad + 17 * hrow0 + 11 * hrow1 + 11 * hrow2 + 5 * hrow3 + 11 * hrow4 + 5 * hrow5 + 5 * hrow6 + (low 7) + 11 * hrow8 + 5 * hrow9 + 5 * hrow10 + (low 11) + 5 * hrow12 + (low 13) + (low 14) + 7 * (low 15) + 13 * hrow16 + 7 * hrow17 + 7 * hrow18 + hrow19 + 7 * hrow20 + hrow21 + hrow22 + 5 * (low 23) + 7 * hrow24 + hrow25 + hrow26 + 5 * (low 27) + hrow28 + 5 * (low 29) + 5 * (low 30) + 11 * hrow31
  omega

private lemma m12_b5_has4_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (7 : ℤ) * v 27 + (1 : ℤ) * v 28 + (7 : ℤ) * v 29 + (7 : ℤ) * v 30 + (13 : ℤ) * v 31 := by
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
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (7 : ℤ) * v 27 + (1 : ℤ) * v 28 + (7 : ℤ) * v 29 + (7 : ℤ) * v 30 + (13 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-14 : ℤ) := by
    linear_combination bad + 15 * hrow0 + 9 * hrow1 + 9 * hrow2 + 3 * hrow3 + 9 * hrow4 + 3 * hrow5 + 3 * hrow6 + 3 * (low 7) + 9 * hrow8 + 3 * hrow9 + 3 * hrow10 + 3 * (low 11) + 3 * hrow12 + 3 * (low 13) + 3 * (low 14) + 9 * (low 15) + 11 * hrow16 + 5 * hrow17 + 5 * hrow18 + (low 19) + 5 * hrow20 + (low 21) + (low 22) + 7 * (low 23) + 5 * hrow24 + (low 25) + (low 26) + 7 * (low 27) + (low 28) + 7 * (low 29) + 7 * (low 30) + 13 * hrow31
  omega

private lemma m12_b5_has4_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (3 : ℤ) * v 21 + (3 : ℤ) * v 22 + (9 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (3 : ℤ) * v 25 + (3 : ℤ) * v 26 + (9 : ℤ) * v 27 + (3 : ℤ) * v 28 + (9 : ℤ) * v 29 + (9 : ℤ) * v 30 + (15 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow19 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow20 : v 3 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 3)
  have hrow21 : v 5 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 5)
  have hrow22 : v 6 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 6)
  have hrow23 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 9)
  have hrow24 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 10)
  have hrow25 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 12)
  have hrow26 : v 17 + v 24 - v 25 ≤ 1 := _join 17 24
  have hrow27 : v 18 + v 20 - v 22 ≤ 1 := _join 18 20
  by_contra! hfail
  have bad : (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (3 : ℤ) * v 21 + (3 : ℤ) * v 22 + (9 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (3 : ℤ) * v 25 + (3 : ℤ) * v 26 + (9 : ℤ) * v 27 + (3 : ℤ) * v 28 + (9 : ℤ) * v 29 + (9 : ℤ) * v 30 + (15 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 13 * hrow0 + 7 * hrow1 + 7 * hrow2 + 7 * hrow3 + 5 * (low 7) + 7 * hrow5 + 5 * (low 11) + 5 * (low 13) + 5 * (low 14) + 5 * (low 15) + 9 * hrow10 + 3 * (low 19) + 3 * (low 21) + 9 * (low 23) + 3 * (low 26) + 9 * (low 27) + 3 * (low 28) + 9 * (low 29) + 9 * (low 30) + 15 * hrow19 + hrow20 + hrow21 + hrow22 + hrow23 + hrow24 + hrow25 + 3 * hrow26 + 3 * hrow27
  omega

private lemma m12_b5_has4_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (13 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (5 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (5 : ℤ) * v 21 + (5 : ℤ) * v 22 + (11 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (5 : ℤ) * v 25 + (5 : ℤ) * v 26 + (11 : ℤ) * v 27 + (5 : ℤ) * v 28 + (11 : ℤ) * v 29 + (11 : ℤ) * v 30 + (17 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow19 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow20 : v 1 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 1)
  have hrow21 : v 2 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 2)
  have hrow22 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 4)
  have hrow23 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 8)
  have hrow24 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow25 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow26 : v 4 + v 24 - v 28 ≤ 1 := _join 4 24
  have hrow27 : v 7 + v 16 - v 23 ≤ 1 := _join 7 16
  have hrow28 : v 8 + v 17 - v 25 ≤ 1 := _join 8 17
  have hrow29 : v 8 + v 18 - v 26 ≤ 1 := _join 8 18
  have hrow30 : v 8 + v 20 - v 28 ≤ 1 := _join 8 20
  have hrow31 : v 10 + v 16 - v 26 ≤ 1 := _join 10 16
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (13 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (5 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (5 : ℤ) * v 21 + (5 : ℤ) * v 22 + (11 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (5 : ℤ) * v 25 + (5 : ℤ) * v 26 + (11 : ℤ) * v 27 + (5 : ℤ) * v 28 + (11 : ℤ) * v 29 + (11 : ℤ) * v 30 + (17 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination 2 * bad + 22 * hrow0 + 2 * (low 3) + 2 * (low 5) + (low 6) + 20 * (low 7) + 2 * (low 9) + 10 * (low 10) + 14 * (low 11) + 14 * (low 13) + 14 * (low 14) + 10 * (low 19) + 10 * (low 21) + 10 * (low 22) + 16 * (low 23) + 8 * (low 25) + 22 * (low 27) + 6 * (low 28) + 22 * (low 29) + 22 * (low 30) + 34 * hrow19 + 10 * hrow20 + 9 * hrow21 + 5 * hrow22 + 2 * hrow23 + hrow24 + 2 * hrow25 + 2 * hrow26 + 6 * hrow27 + 2 * hrow28 + 2 * hrow29 + 2 * hrow30 + 8 * hrow31
  omega

private lemma m12_b5_has4_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (9 : ℤ) * v 11 + (3 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (15 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (1 : ℤ) * v 17 + (1 : ℤ) * v 18 + (7 : ℤ) * v 19 + (1 : ℤ) * v 20 + (7 : ℤ) * v 21 + (7 : ℤ) * v 22 + (13 : ℤ) * v 23 + (1 : ℤ) * v 24 + (7 : ℤ) * v 25 + (7 : ℤ) * v 26 + (13 : ℤ) * v 27 + (7 : ℤ) * v 28 + (13 : ℤ) * v 29 + (13 : ℤ) * v 30 + (19 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow20 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow21 : v 0 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 0)
  have hrow22 : v 1 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 1)
  have hrow23 : v 2 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 2)
  have hrow24 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 4)
  have hrow25 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 8)
  have hrow26 : v 1 + v 16 - v 17 ≤ 1 := _join 1 16
  have hrow27 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow28 : v 2 + v 16 - v 18 ≤ 1 := _join 2 16
  have hrow29 : v 4 + v 16 - v 20 ≤ 1 := _join 4 16
  have hrow30 : v 8 + v 16 - v 24 ≤ 1 := _join 8 16
  have hrow31 : v 12 + v 16 - v 28 ≤ 1 := _join 12 16
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (9 : ℤ) * v 11 + (3 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (15 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (1 : ℤ) * v 17 + (1 : ℤ) * v 18 + (7 : ℤ) * v 19 + (1 : ℤ) * v 20 + (7 : ℤ) * v 21 + (7 : ℤ) * v 22 + (13 : ℤ) * v 23 + (1 : ℤ) * v 24 + (7 : ℤ) * v 25 + (7 : ℤ) * v 26 + (13 : ℤ) * v 27 + (7 : ℤ) * v 28 + (13 : ℤ) * v 29 + (13 : ℤ) * v 30 + (19 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-14 : ℤ) := by
    linear_combination bad + 3 * (low 3) + 3 * (low 5) + 2 * (low 6) + 9 * (low 7) + 3 * (low 9) + 3 * (low 10) + 9 * (low 11) + 4 * (low 12) + 9 * (low 13) + 9 * (low 14) + 7 * (low 19) + 7 * (low 21) + 7 * (low 22) + 13 * (low 23) + 7 * (low 25) + 7 * (low 26) + 13 * (low 27) + 6 * (low 28) + 13 * (low 29) + 13 * (low 30) + 19 * hrow20 + 9 * hrow21 + 2 * hrow22 + hrow23 + hrow24 + 2 * hrow25 + hrow26 + hrow27 + hrow28 + hrow29 + hrow30 + hrow31
  omega

private lemma m12_b5_has4_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (11 : ℤ) ≤ (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (11 : ℤ) * v 11 + (5 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (17 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (3 : ℤ) * v 17 + (3 : ℤ) * v 18 + (9 : ℤ) * v 19 + (3 : ℤ) * v 20 + (9 : ℤ) * v 21 + (9 : ℤ) * v 22 + (15 : ℤ) * v 23 + (3 : ℤ) * v 24 + (9 : ℤ) * v 25 + (9 : ℤ) * v 26 + (15 : ℤ) * v 27 + (9 : ℤ) * v 28 + (15 : ℤ) * v 29 + (15 : ℤ) * v 30 + (21 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow25 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow26 : v 0 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 0)
  have hrow27 : v 1 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 1)
  have hrow28 : v 2 + v 16 - v 18 ≤ 1 := _join 2 16
  have hrow29 : v 4 + v 16 - v 20 ≤ 1 := _join 4 16
  have hrow30 : v 8 + v 16 - v 24 ≤ 1 := _join 8 16
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (11 : ℤ) * v 11 + (5 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (17 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (3 : ℤ) * v 17 + (3 : ℤ) * v 18 + (9 : ℤ) * v 19 + (3 : ℤ) * v 20 + (9 : ℤ) * v 21 + (9 : ℤ) * v 22 + (15 : ℤ) * v 23 + (3 : ℤ) * v 24 + (9 : ℤ) * v 25 + (9 : ℤ) * v 26 + (15 : ℤ) * v 27 + (9 : ℤ) * v 28 + (15 : ℤ) * v 29 + (15 : ℤ) * v 30 + (21 : ℤ) * v 31 ≤ (10 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-8 : ℤ) := by
    linear_combination bad + 5 * (low 3) + 5 * (low 5) + 5 * (low 6) + 11 * (low 7) + 5 * (low 9) + 5 * (low 10) + 11 * (low 11) + 5 * (low 12) + 11 * (low 13) + 11 * (low 14) + 9 * (low 15) + 3 * (low 17) + 2 * (low 18) + 9 * (low 19) + 2 * (low 20) + 9 * (low 21) + 9 * (low 22) + 15 * (low 23) + 2 * (low 24) + 9 * (low 25) + 9 * (low 26) + 15 * (low 27) + 9 * (low 28) + 15 * (low 29) + 15 * (low 30) + 21 * hrow25 + 7 * hrow26 + hrow27 + hrow28 + hrow29 + hrow30
  omega

private lemma fiber_m12_b5_has4 (k : ℕ) (hk : k ≤ 7) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen15 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 4 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 6 ≤ k + U.card) :
    (if k = 0 then -11 else if k = 7 then 11 else 0 : ℤ) ≤
      ∑ U ∈ D, (2 * ((U ∩ univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)).card : ℤ) + 4 * (U.card : ℤ) + 2 * (k : ℤ) - 21) := by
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
      rcases h with hi | ⟨hk0, hi0 | his⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
      · exact his ▸ h15D hk0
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
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hsub : ∀ i ∈ List.range 32, ((d i ∩ univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (2 * ((d i ∩ univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)).card : ℤ) + 4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 21) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (2 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) + 4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 21) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi, hsub i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 0 < (d i).card ∧ (d i).card < 4 := by decide +kernel
    have hfx : ∀ i ∈ ([0,15,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_0 v bit join force15 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-11 : ℤ) ≤ ((-21 : ℤ) * v 0 + ((-15 : ℤ) * v 1 + ((-15 : ℤ) * v 2 + ((-9 : ℤ) * v 3 + ((-15 : ℤ) * v 4 + ((-9 : ℤ) * v 5 + ((-9 : ℤ) * v 6 + ((-3 : ℤ) * v 7 + ((-15 : ℤ) * v 8 + ((-9 : ℤ) * v 9 + ((-9 : ℤ) * v 10 + ((-3 : ℤ) * v 11 + ((-9 : ℤ) * v 12 + ((-3 : ℤ) * v 13 + ((-3 : ℤ) * v 14 + ((3 : ℤ) * v 15 + ((-17 : ℤ) * v 16 + ((-11 : ℤ) * v 17 + ((-11 : ℤ) * v 18 + ((-5 : ℤ) * v 19 + ((-11 : ℤ) * v 20 + ((-5 : ℤ) * v 21 + ((-5 : ℤ) * v 22 + ((1 : ℤ) * v 23 + ((-11 : ℤ) * v 24 + ((-5 : ℤ) * v 25 + ((-5 : ℤ) * v 26 + ((1 : ℤ) * v 27 + ((-5 : ℤ) * v 28 + ((1 : ℤ) * v 29 + ((1 : ℤ) * v 30 + ((7 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 1 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_1 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-19 : ℤ) * v 0 + ((-13 : ℤ) * v 1 + ((-13 : ℤ) * v 2 + ((-7 : ℤ) * v 3 + ((-13 : ℤ) * v 4 + ((-7 : ℤ) * v 5 + ((-7 : ℤ) * v 6 + ((-1 : ℤ) * v 7 + ((-13 : ℤ) * v 8 + ((-7 : ℤ) * v 9 + ((-7 : ℤ) * v 10 + ((-1 : ℤ) * v 11 + ((-7 : ℤ) * v 12 + ((-1 : ℤ) * v 13 + ((-1 : ℤ) * v 14 + ((5 : ℤ) * v 15 + ((-15 : ℤ) * v 16 + ((-9 : ℤ) * v 17 + ((-9 : ℤ) * v 18 + ((-3 : ℤ) * v 19 + ((-9 : ℤ) * v 20 + ((-3 : ℤ) * v 21 + ((-3 : ℤ) * v 22 + ((3 : ℤ) * v 23 + ((-9 : ℤ) * v 24 + ((-3 : ℤ) * v 25 + ((-3 : ℤ) * v 26 + ((3 : ℤ) * v 27 + ((-3 : ℤ) * v 28 + ((3 : ℤ) * v 29 + ((3 : ℤ) * v 30 + ((9 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 2 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_2 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-17 : ℤ) * v 0 + ((-11 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-11 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((7 : ℤ) * v 15 + ((-13 : ℤ) * v 16 + ((-7 : ℤ) * v 17 + ((-7 : ℤ) * v 18 + ((-1 : ℤ) * v 19 + ((-7 : ℤ) * v 20 + ((-1 : ℤ) * v 21 + ((-1 : ℤ) * v 22 + ((5 : ℤ) * v 23 + ((-7 : ℤ) * v 24 + ((-1 : ℤ) * v 25 + ((-1 : ℤ) * v 26 + ((5 : ℤ) * v 27 + ((-1 : ℤ) * v 28 + ((5 : ℤ) * v 29 + ((5 : ℤ) * v 30 + ((11 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 3 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_3 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((9 : ℤ) * v 15 + ((-11 : ℤ) * v 16 + ((-5 : ℤ) * v 17 + ((-5 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-5 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((7 : ℤ) * v 23 + ((-5 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((7 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((7 : ℤ) * v 29 + ((7 : ℤ) * v 30 + ((13 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 4 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_4 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((11 : ℤ) * v 15 + ((-9 : ℤ) * v 16 + ((-3 : ℤ) * v 17 + ((-3 : ℤ) * v 18 + ((3 : ℤ) * v 19 + ((-3 : ℤ) * v 20 + ((3 : ℤ) * v 21 + ((3 : ℤ) * v 22 + ((9 : ℤ) * v 23 + ((-3 : ℤ) * v 24 + ((3 : ℤ) * v 25 + ((3 : ℤ) * v 26 + ((9 : ℤ) * v 27 + ((3 : ℤ) * v 28 + ((9 : ℤ) * v 29 + ((9 : ℤ) * v 30 + ((15 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 5 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_5 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((7 : ℤ) * v 14 + ((13 : ℤ) * v 15 + ((-7 : ℤ) * v 16 + ((-1 : ℤ) * v 17 + ((-1 : ℤ) * v 18 + ((5 : ℤ) * v 19 + ((-1 : ℤ) * v 20 + ((5 : ℤ) * v 21 + ((5 : ℤ) * v 22 + ((11 : ℤ) * v 23 + ((-1 : ℤ) * v 24 + ((5 : ℤ) * v 25 + ((5 : ℤ) * v 26 + ((11 : ℤ) * v 27 + ((5 : ℤ) * v 28 + ((11 : ℤ) * v 29 + ((11 : ℤ) * v 30 + ((17 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_6 v bit join force15 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((9 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((3 : ℤ) * v 10 + ((9 : ℤ) * v 11 + ((3 : ℤ) * v 12 + ((9 : ℤ) * v 13 + ((9 : ℤ) * v 14 + ((15 : ℤ) * v 15 + ((-5 : ℤ) * v 16 + ((1 : ℤ) * v 17 + ((1 : ℤ) * v 18 + ((7 : ℤ) * v 19 + ((1 : ℤ) * v 20 + ((7 : ℤ) * v 21 + ((7 : ℤ) * v 22 + ((13 : ℤ) * v 23 + ((1 : ℤ) * v 24 + ((7 : ℤ) * v 25 + ((7 : ℤ) * v 26 + ((13 : ℤ) * v 27 + ((7 : ℤ) * v 28 + ((13 : ℤ) * v 29 + ((13 : ℤ) * v 30 + ((19 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m12_b5_has4_layer_7 v bit join force15 (fun i hi => stable i (hfx i hi))
    change (11 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((11 : ℤ) * v 7 + ((-1 : ℤ) * v 8 + ((5 : ℤ) * v 9 + ((5 : ℤ) * v 10 + ((11 : ℤ) * v 11 + ((5 : ℤ) * v 12 + ((11 : ℤ) * v 13 + ((11 : ℤ) * v 14 + ((17 : ℤ) * v 15 + ((-3 : ℤ) * v 16 + ((3 : ℤ) * v 17 + ((3 : ℤ) * v 18 + ((9 : ℤ) * v 19 + ((3 : ℤ) * v 20 + ((9 : ℤ) * v 21 + ((9 : ℤ) * v 22 + ((15 : ℤ) * v 23 + ((3 : ℤ) * v 24 + ((9 : ℤ) * v 25 + ((9 : ℤ) * v 26 + ((15 : ℤ) * v 27 + ((9 : ℤ) * v 28 + ((15 : ℤ) * v 29 + ((15 : ℤ) * v 30 + ((21 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m12_b5_only5_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,31] : List ℕ), v i = 1) :
    (-14 : ℤ) ≤ (-17 : ℤ) * v 0 + (-13 : ℤ) * v 1 + (-13 : ℤ) * v 2 + (-9 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-9 : ℤ) * v 5 + (-9 : ℤ) * v 6 + (-5 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-9 : ℤ) * v 9 + (-9 : ℤ) * v 10 + (-5 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (-5 : ℤ) * v 13 + (-5 : ℤ) * v 14 + (-1 : ℤ) * v 15 + (-13 : ℤ) * v 16 + (-9 : ℤ) * v 17 + (-9 : ℤ) * v 18 + (-5 : ℤ) * v 19 + (-9 : ℤ) * v 20 + (-5 : ℤ) * v 21 + (-5 : ℤ) * v 22 + (-1 : ℤ) * v 23 + (-9 : ℤ) * v 24 + (-5 : ℤ) * v 25 + (-5 : ℤ) * v 26 + (-1 : ℤ) * v 27 + (-5 : ℤ) * v 28 + (-1 : ℤ) * v 29 + (-1 : ℤ) * v 30 + (3 : ℤ) * v 31 := by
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
  have hrow15 : v 15 ≤ 0 := (_small 15 (by decide +kernel)).le
  have hrow16 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow17 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow18 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow19 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow20 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow21 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow22 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow23 : v 23 ≤ 0 := (_small 23 (by decide +kernel)).le
  have hrow24 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow25 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow26 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow27 : v 27 ≤ 0 := (_small 27 (by decide +kernel)).le
  have hrow28 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow29 : v 29 ≤ 0 := (_small 29 (by decide +kernel)).le
  have hrow30 : v 30 ≤ 0 := (_small 30 (by decide +kernel)).le
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-17 : ℤ) * v 0 + (-13 : ℤ) * v 1 + (-13 : ℤ) * v 2 + (-9 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-9 : ℤ) * v 5 + (-9 : ℤ) * v 6 + (-5 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-9 : ℤ) * v 9 + (-9 : ℤ) * v 10 + (-5 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (-5 : ℤ) * v 13 + (-5 : ℤ) * v 14 + (-1 : ℤ) * v 15 + (-13 : ℤ) * v 16 + (-9 : ℤ) * v 17 + (-9 : ℤ) * v 18 + (-5 : ℤ) * v 19 + (-9 : ℤ) * v 20 + (-5 : ℤ) * v 21 + (-5 : ℤ) * v 22 + (-1 : ℤ) * v 23 + (-9 : ℤ) * v 24 + (-5 : ℤ) * v 25 + (-5 : ℤ) * v 26 + (-1 : ℤ) * v 27 + (-5 : ℤ) * v 28 + (-1 : ℤ) * v 29 + (-1 : ℤ) * v 30 + (3 : ℤ) * v 31 ≤ (-15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 17 * (high 0) + 13 * hrow1 + 13 * hrow2 + 9 * hrow3 + 13 * hrow4 + 9 * hrow5 + 9 * hrow6 + 5 * hrow7 + 13 * hrow8 + 9 * hrow9 + 9 * hrow10 + 5 * hrow11 + 9 * hrow12 + 5 * hrow13 + 5 * hrow14 + hrow15 + 13 * hrow16 + 9 * hrow17 + 9 * hrow18 + 5 * hrow19 + 9 * hrow20 + 5 * hrow21 + 5 * hrow22 + hrow23 + 9 * hrow24 + 5 * hrow25 + 5 * hrow26 + hrow27 + 5 * hrow28 + hrow29 + hrow30 + 3 * hrow31
  omega

private lemma m12_b5_only5_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-15 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (1 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-7 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-3 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-3 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (1 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-3 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (1 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (1 : ℤ) * v 29 + (1 : ℤ) * v 30 + (5 : ℤ) * v 31 := by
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
  have bad : (-15 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (1 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-7 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-3 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-3 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (1 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-3 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (1 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (1 : ℤ) * v 29 + (1 : ℤ) * v 30 + (5 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-6 : ℤ) := by
    linear_combination bad + 15 * hrow0 + 11 * hrow1 + 11 * hrow2 + 7 * hrow3 + 11 * hrow4 + 7 * hrow5 + 7 * hrow6 + 3 * hrow7 + 11 * hrow8 + 7 * hrow9 + 7 * hrow10 + 3 * hrow11 + 7 * hrow12 + 3 * hrow13 + 3 * hrow14 + (low 15) + 11 * hrow16 + 7 * hrow17 + 7 * hrow18 + 3 * hrow19 + 7 * hrow20 + 3 * hrow21 + 3 * hrow22 + (low 23) + 7 * hrow24 + 3 * hrow25 + 3 * hrow26 + (low 27) + 3 * hrow28 + (low 29) + (low 30) + 5 * hrow31
  omega

private lemma m12_b5_only5_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (7 : ℤ) * v 31 := by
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
  have bad : (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (7 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-8 : ℤ) := by
    linear_combination bad + 13 * hrow0 + 9 * hrow1 + 9 * hrow2 + 5 * hrow3 + 9 * hrow4 + 5 * hrow5 + 5 * hrow6 + hrow7 + 9 * hrow8 + 5 * hrow9 + 5 * hrow10 + hrow11 + 5 * hrow12 + hrow13 + hrow14 + 3 * (low 15) + 9 * hrow16 + 5 * hrow17 + 5 * hrow18 + hrow19 + 5 * hrow20 + hrow21 + hrow22 + 3 * (low 23) + 5 * hrow24 + hrow25 + hrow26 + 3 * (low 27) + hrow28 + 3 * (low 29) + 3 * (low 30) + 7 * hrow31
  omega

private lemma m12_b5_only5_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (9 : ℤ) * v 31 := by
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
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (9 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 11 * hrow0 + 7 * hrow1 + 7 * hrow2 + 3 * hrow3 + 7 * hrow4 + 3 * hrow5 + 3 * hrow6 + (low 7) + 7 * hrow8 + 3 * hrow9 + 3 * hrow10 + (low 11) + 3 * hrow12 + (low 13) + (low 14) + 5 * (low 15) + 7 * hrow16 + 3 * hrow17 + 3 * hrow18 + (low 19) + 3 * hrow20 + (low 21) + (low 22) + 5 * (low 23) + 3 * hrow24 + (low 25) + (low 26) + 5 * (low 27) + (low 28) + 5 * (low 29) + 5 * (low 30) + 9 * hrow31
  omega

private lemma m12_b5_only5_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (3 : ℤ) * v 21 + (3 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (3 : ℤ) * v 25 + (3 : ℤ) * v 26 + (7 : ℤ) * v 27 + (3 : ℤ) * v 28 + (7 : ℤ) * v 29 + (7 : ℤ) * v 30 + (11 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow21 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow22 : v 3 + v 9 - v 11 ≤ 1 := _join 3 9
  have hrow23 : v 5 + v 20 - v 21 ≤ 1 := _join 5 20
  have hrow24 : v 6 + v 10 - v 14 ≤ 1 := _join 6 10
  have hrow25 : v 12 + v 17 - v 29 ≤ 1 := _join 12 17
  have hrow26 : v 18 + v 24 - v 26 ≤ 1 := _join 18 24
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (3 : ℤ) * v 21 + (3 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (3 : ℤ) * v 25 + (3 : ℤ) * v 26 + (7 : ℤ) * v 27 + (3 : ℤ) * v 28 + (7 : ℤ) * v 29 + (7 : ℤ) * v 30 + (11 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 9 * hrow0 + 5 * hrow1 + 5 * hrow2 + 5 * hrow3 + 3 * (low 7) + 5 * hrow5 + 2 * (low 11) + 3 * (low 13) + 2 * (low 14) + 7 * (low 15) + 5 * hrow10 + 3 * (low 19) + 2 * (low 21) + 3 * (low 22) + 7 * (low 23) + 3 * (low 25) + 2 * (low 26) + 7 * (low 27) + 3 * (low 28) + 6 * (low 29) + 7 * (low 30) + 11 * hrow21 + hrow22 + hrow23 + hrow24 + hrow25 + hrow26
  omega

private lemma m12_b5_only5_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-7 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (9 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (1 : ℤ) * v 17 + (1 : ℤ) * v 18 + (5 : ℤ) * v 19 + (1 : ℤ) * v 20 + (5 : ℤ) * v 21 + (5 : ℤ) * v 22 + (9 : ℤ) * v 23 + (1 : ℤ) * v 24 + (5 : ℤ) * v 25 + (5 : ℤ) * v 26 + (9 : ℤ) * v 27 + (5 : ℤ) * v 28 + (9 : ℤ) * v 29 + (9 : ℤ) * v 30 + (13 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow20 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow21 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow22 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow23 : v 1 + v 16 - v 17 ≤ 1 := _join 1 16
  have hrow24 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow25 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow26 : v 2 + v 16 - v 18 ≤ 1 := _join 2 16
  have hrow27 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow28 : v 4 + v 16 - v 20 ≤ 1 := _join 4 16
  have hrow29 : v 8 + v 16 - v 24 ≤ 1 := _join 8 16
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (9 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (1 : ℤ) * v 17 + (1 : ℤ) * v 18 + (5 : ℤ) * v 19 + (1 : ℤ) * v 20 + (5 : ℤ) * v 21 + (5 : ℤ) * v 22 + (9 : ℤ) * v 23 + (1 : ℤ) * v 24 + (5 : ℤ) * v 25 + (5 : ℤ) * v 26 + (9 : ℤ) * v 27 + (5 : ℤ) * v 28 + (9 : ℤ) * v 29 + (9 : ℤ) * v 30 + (13 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination 2 * bad + 14 * hrow0 + 2 * (low 5) + 10 * (low 7) + (low 10) + 10 * (low 11) + 10 * (low 13) + 10 * (low 14) + 18 * (low 15) + (low 18) + 10 * (low 19) + 10 * (low 21) + 10 * (low 22) + 18 * (low 23) + (low 24) + 10 * (low 25) + 10 * (low 26) + 18 * (low 27) + 10 * (low 28) + 18 * (low 29) + 18 * (low 30) + 26 * hrow20 + 2 * hrow21 + 2 * hrow22 + 2 * hrow23 + 2 * hrow24 + hrow25 + hrow26 + 2 * hrow27 + 2 * hrow28 + hrow29
  omega

private lemma m12_b5_only5_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (11 : ℤ) * v 15 + (-1 : ℤ) * v 16 + (3 : ℤ) * v 17 + (3 : ℤ) * v 18 + (7 : ℤ) * v 19 + (3 : ℤ) * v 20 + (7 : ℤ) * v 21 + (7 : ℤ) * v 22 + (11 : ℤ) * v 23 + (3 : ℤ) * v 24 + (7 : ℤ) * v 25 + (7 : ℤ) * v 26 + (11 : ℤ) * v 27 + (7 : ℤ) * v 28 + (11 : ℤ) * v 29 + (11 : ℤ) * v 30 + (15 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow26 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow27 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow28 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow29 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow30 : v 4 + v 16 - v 20 ≤ 1 := _join 4 16
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (11 : ℤ) * v 15 + (-1 : ℤ) * v 16 + (3 : ℤ) * v 17 + (3 : ℤ) * v 18 + (7 : ℤ) * v 19 + (3 : ℤ) * v 20 + (7 : ℤ) * v 21 + (7 : ℤ) * v 22 + (11 : ℤ) * v 23 + (3 : ℤ) * v 24 + (7 : ℤ) * v 25 + (7 : ℤ) * v 26 + (11 : ℤ) * v 27 + (7 : ℤ) * v 28 + (11 : ℤ) * v 29 + (11 : ℤ) * v 30 + (15 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination 2 * bad + 10 * (high 0) + 5 * (low 3) + 6 * (low 5) + 6 * (low 6) + 14 * (low 7) + 5 * (low 9) + 5 * (low 10) + 14 * (low 11) + 6 * (low 12) + 14 * (low 13) + 14 * (low 14) + 22 * (low 15) + 6 * (low 17) + 6 * (low 18) + 14 * (low 19) + 4 * (low 20) + 14 * (low 21) + 14 * (low 22) + 22 * (low 23) + 6 * (low 24) + 14 * (low 25) + 14 * (low 26) + 22 * (low 27) + 14 * (low 28) + 22 * (low 29) + 22 * (low 30) + 30 * hrow26 + hrow27 + hrow28 + hrow29 + 2 * hrow30
  omega

private lemma m12_b5_only5_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (14 : ℤ) ≤ (-3 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (9 : ℤ) * v 7 + (1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (9 : ℤ) * v 11 + (5 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (13 : ℤ) * v 15 + (1 : ℤ) * v 16 + (5 : ℤ) * v 17 + (5 : ℤ) * v 18 + (9 : ℤ) * v 19 + (5 : ℤ) * v 20 + (9 : ℤ) * v 21 + (9 : ℤ) * v 22 + (13 : ℤ) * v 23 + (5 : ℤ) * v 24 + (9 : ℤ) * v 25 + (9 : ℤ) * v 26 + (13 : ℤ) * v 27 + (9 : ℤ) * v 28 + (13 : ℤ) * v 29 + (13 : ℤ) * v 30 + (17 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-3 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (9 : ℤ) * v 7 + (1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (9 : ℤ) * v 11 + (5 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (13 : ℤ) * v 15 + (1 : ℤ) * v 16 + (5 : ℤ) * v 17 + (5 : ℤ) * v 18 + (9 : ℤ) * v 19 + (5 : ℤ) * v 20 + (9 : ℤ) * v 21 + (9 : ℤ) * v 22 + (13 : ℤ) * v 23 + (5 : ℤ) * v 24 + (9 : ℤ) * v 25 + (9 : ℤ) * v 26 + (13 : ℤ) * v 27 + (9 : ℤ) * v 28 + (13 : ℤ) * v 29 + (13 : ℤ) * v 30 + (17 : ℤ) * v 31 ≤ (13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 3 * (high 0) + (low 1) + (low 2) + 5 * (low 3) + (low 4) + 5 * (low 5) + 5 * (low 6) + 9 * (low 7) + (low 8) + 5 * (low 9) + 5 * (low 10) + 9 * (low 11) + 5 * (low 12) + 9 * (low 13) + 9 * (low 14) + 13 * (low 15) + (low 16) + 5 * (low 17) + 5 * (low 18) + 9 * (low 19) + 5 * (low 20) + 9 * (low 21) + 9 * (low 22) + 13 * (low 23) + 5 * (low 24) + 9 * (low 25) + 9 * (low 26) + 13 * (low 27) + 9 * (low 28) + 13 * (low 29) + 13 * (low 30) + 17 * hrow31
  omega

private lemma fiber_m12_b5_only5 (k : ℕ) (hk : k ≤ 7) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 5 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 6 ≤ k + U.card) :
    (if k = 0 then -14 else if k = 7 then 14 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 17) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi0⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 5) : v i = 0 := by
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
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 17) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 17) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 0 < (d i).card ∧ (d i).card < 5 := by decide +kernel
    have hfx : ∀ i ∈ ([0,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-14 : ℤ) ≤ ((-17 : ℤ) * v 0 + ((-13 : ℤ) * v 1 + ((-13 : ℤ) * v 2 + ((-9 : ℤ) * v 3 + ((-13 : ℤ) * v 4 + ((-9 : ℤ) * v 5 + ((-9 : ℤ) * v 6 + ((-5 : ℤ) * v 7 + ((-13 : ℤ) * v 8 + ((-9 : ℤ) * v 9 + ((-9 : ℤ) * v 10 + ((-5 : ℤ) * v 11 + ((-9 : ℤ) * v 12 + ((-5 : ℤ) * v 13 + ((-5 : ℤ) * v 14 + ((-1 : ℤ) * v 15 + ((-13 : ℤ) * v 16 + ((-9 : ℤ) * v 17 + ((-9 : ℤ) * v 18 + ((-5 : ℤ) * v 19 + ((-9 : ℤ) * v 20 + ((-5 : ℤ) * v 21 + ((-5 : ℤ) * v 22 + ((-1 : ℤ) * v 23 + ((-9 : ℤ) * v 24 + ((-5 : ℤ) * v 25 + ((-5 : ℤ) * v 26 + ((-1 : ℤ) * v 27 + ((-5 : ℤ) * v 28 + ((-1 : ℤ) * v 29 + ((-1 : ℤ) * v 30 + ((3 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 1 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_1 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-11 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-7 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-7 : ℤ) * v 5 + ((-7 : ℤ) * v 6 + ((-3 : ℤ) * v 7 + ((-11 : ℤ) * v 8 + ((-7 : ℤ) * v 9 + ((-7 : ℤ) * v 10 + ((-3 : ℤ) * v 11 + ((-7 : ℤ) * v 12 + ((-3 : ℤ) * v 13 + ((-3 : ℤ) * v 14 + ((1 : ℤ) * v 15 + ((-11 : ℤ) * v 16 + ((-7 : ℤ) * v 17 + ((-7 : ℤ) * v 18 + ((-3 : ℤ) * v 19 + ((-7 : ℤ) * v 20 + ((-3 : ℤ) * v 21 + ((-3 : ℤ) * v 22 + ((1 : ℤ) * v 23 + ((-7 : ℤ) * v 24 + ((-3 : ℤ) * v 25 + ((-3 : ℤ) * v 26 + ((1 : ℤ) * v 27 + ((-3 : ℤ) * v 28 + ((1 : ℤ) * v 29 + ((1 : ℤ) * v 30 + ((5 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 2 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_2 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((-1 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((-1 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((-1 : ℤ) * v 13 + ((-1 : ℤ) * v 14 + ((3 : ℤ) * v 15 + ((-9 : ℤ) * v 16 + ((-5 : ℤ) * v 17 + ((-5 : ℤ) * v 18 + ((-1 : ℤ) * v 19 + ((-5 : ℤ) * v 20 + ((-1 : ℤ) * v 21 + ((-1 : ℤ) * v 22 + ((3 : ℤ) * v 23 + ((-5 : ℤ) * v 24 + ((-1 : ℤ) * v 25 + ((-1 : ℤ) * v 26 + ((3 : ℤ) * v 27 + ((-1 : ℤ) * v 28 + ((3 : ℤ) * v 29 + ((3 : ℤ) * v 30 + ((7 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 3 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((5 : ℤ) * v 15 + ((-7 : ℤ) * v 16 + ((-3 : ℤ) * v 17 + ((-3 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-3 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((5 : ℤ) * v 23 + ((-3 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((5 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((5 : ℤ) * v 29 + ((5 : ℤ) * v 30 + ((9 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 4 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((7 : ℤ) * v 15 + ((-5 : ℤ) * v 16 + ((-1 : ℤ) * v 17 + ((-1 : ℤ) * v 18 + ((3 : ℤ) * v 19 + ((-1 : ℤ) * v 20 + ((3 : ℤ) * v 21 + ((3 : ℤ) * v 22 + ((7 : ℤ) * v 23 + ((-1 : ℤ) * v 24 + ((3 : ℤ) * v 25 + ((3 : ℤ) * v 26 + ((7 : ℤ) * v 27 + ((3 : ℤ) * v 28 + ((7 : ℤ) * v 29 + ((7 : ℤ) * v 30 + ((11 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 5 + (d i).card < 6 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_5 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((9 : ℤ) * v 15 + ((-3 : ℤ) * v 16 + ((1 : ℤ) * v 17 + ((1 : ℤ) * v 18 + ((5 : ℤ) * v 19 + ((1 : ℤ) * v 20 + ((5 : ℤ) * v 21 + ((5 : ℤ) * v 22 + ((9 : ℤ) * v 23 + ((1 : ℤ) * v 24 + ((5 : ℤ) * v 25 + ((5 : ℤ) * v 26 + ((9 : ℤ) * v 27 + ((5 : ℤ) * v 28 + ((9 : ℤ) * v 29 + ((9 : ℤ) * v 30 + ((13 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-1 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((3 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((3 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((7 : ℤ) * v 14 + ((11 : ℤ) * v 15 + ((-1 : ℤ) * v 16 + ((3 : ℤ) * v 17 + ((3 : ℤ) * v 18 + ((7 : ℤ) * v 19 + ((3 : ℤ) * v 20 + ((7 : ℤ) * v 21 + ((7 : ℤ) * v 22 + ((11 : ℤ) * v 23 + ((3 : ℤ) * v 24 + ((7 : ℤ) * v 25 + ((7 : ℤ) * v 26 + ((11 : ℤ) * v 27 + ((7 : ℤ) * v 28 + ((11 : ℤ) * v 29 + ((11 : ℤ) * v 30 + ((15 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (7 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m12_b5_only5_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (14 : ℤ) ≤ ((-3 : ℤ) * v 0 + ((1 : ℤ) * v 1 + ((1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((9 : ℤ) * v 7 + ((1 : ℤ) * v 8 + ((5 : ℤ) * v 9 + ((5 : ℤ) * v 10 + ((9 : ℤ) * v 11 + ((5 : ℤ) * v 12 + ((9 : ℤ) * v 13 + ((9 : ℤ) * v 14 + ((13 : ℤ) * v 15 + ((1 : ℤ) * v 16 + ((5 : ℤ) * v 17 + ((5 : ℤ) * v 18 + ((9 : ℤ) * v 19 + ((5 : ℤ) * v 20 + ((9 : ℤ) * v 21 + ((9 : ℤ) * v 22 + ((13 : ℤ) * v 23 + ((5 : ℤ) * v 24 + ((9 : ℤ) * v 25 + ((9 : ℤ) * v 26 + ((13 : ℤ) * v 27 + ((9 : ℤ) * v 28 + ((13 : ℤ) * v 29 + ((13 : ℤ) * v 30 + ((17 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m13_b3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7] : List ℕ), v i = 1) :
    (-20 : ℤ) ≤ (-22 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (2 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-22 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (2 : ℤ) * v 7 ≤ (-21 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 22 * (high 0) + 14 * hrow1 + 14 * hrow2 + 6 * hrow3 + 14 * hrow4 + 6 * hrow5 + 6 * hrow6 + 2 * hrow7
  omega

private lemma m13_b3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (10 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (10 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 6 * hrow1 + 6 * hrow2 + 2 * (low 3) + 6 * hrow4 + 2 * (low 5) + 2 * (low 6) + 10 * hrow7
  omega

private lemma m13_b3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (12 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (12 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 12 * hrow0 + 4 * hrow1 + 4 * hrow2 + 4 * (low 3) + 4 * hrow4 + 4 * (low 5) + 4 * (low 6) + 12 * hrow7
  omega

private lemma m13_b3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (14 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow4 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow5 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow6 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow7 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (14 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-12 : ℤ) := by
    linear_combination bad + 10 * hrow0 + 5 * (low 3) + 5 * (low 5) + 5 * (low 6) + 14 * hrow4 + hrow5 + hrow6 + hrow7
  omega

private lemma m13_b3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (8 : ℤ) * v 3 + (0 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (16 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow4 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (8 : ℤ) * v 3 + (0 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (16 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 8 * (high 0) + 8 * (low 3) + 8 * (low 5) + 8 * (low 6) + 16 * hrow4
  omega

private lemma m13_b3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (10 : ℤ) * v 3 + (2 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (18 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (10 : ℤ) * v 3 + (2 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (18 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 6 * (high 0) + 2 * (low 1) + 2 * (low 2) + 10 * (low 3) + 2 * (low 4) + 10 * (low 5) + 10 * (low 6) + 18 * hrow7
  omega

private lemma m13_b3_layer_9 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-4 : ℤ) * v 0 + (4 : ℤ) * v 1 + (4 : ℤ) * v 2 + (12 : ℤ) * v 3 + (4 : ℤ) * v 4 + (12 : ℤ) * v 5 + (12 : ℤ) * v 6 + (20 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-4 : ℤ) * v 0 + (4 : ℤ) * v 1 + (4 : ℤ) * v 2 + (12 : ℤ) * v 3 + (4 : ℤ) * v 4 + (12 : ℤ) * v 5 + (12 : ℤ) * v 6 + (20 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination bad + 4 * (high 0) + 4 * (low 1) + 4 * (low 2) + 12 * (low 3) + 4 * (low 4) + 12 * (low 5) + 12 * (low 6) + 20 * hrow7
  omega

private lemma m13_b3_layer_10 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (20 : ℤ) ≤ (-2 : ℤ) * v 0 + (6 : ℤ) * v 1 + (6 : ℤ) * v 2 + (14 : ℤ) * v 3 + (6 : ℤ) * v 4 + (14 : ℤ) * v 5 + (14 : ℤ) * v 6 + (22 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow7 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-2 : ℤ) * v 0 + (6 : ℤ) * v 1 + (6 : ℤ) * v 2 + (14 : ℤ) * v 3 + (6 : ℤ) * v 4 + (14 : ℤ) * v 5 + (14 : ℤ) * v 6 + (22 : ℤ) * v 7 ≤ (19 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * (high 0) + 6 * (low 1) + 6 * (low 2) + 14 * (low 3) + 6 * (low 4) + 14 * (low 5) + 14 * (low 6) + 22 * hrow7
  omega

private lemma fiber_m13_b3 (k : ℕ) (hk : k ≤ 10) (D : Finset (Finset (Fin 3)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 7 ≤ k + U.card) :
    (if k = 0 then -20 else if k = 10 then 20 else 0 : ℤ) ≤
      ∑ U ∈ D, (8 * (U.card : ℤ) + 2 * (k : ℤ) - 22) := by
  let d (i : ℕ) : Finset (Fin 3) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 3
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi0⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 7) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 8).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 8).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 8, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 8).map (fun i => (8 * ((d i).card : ℤ) + 2 * (k : ℤ) - 22) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 8).map (fun i => (8 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 22) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have hfx : ∀ i ∈ ([0,7] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-20 : ℤ) ≤ ((-22 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((2 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), 4 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((10 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4] : List ℕ), 5 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_5 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((12 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 6 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_6 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((14 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (7 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((8 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((8 : ℤ) * v 5 + ((8 : ℤ) * v 6 + ((16 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (8 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_8 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((10 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((10 : ℤ) * v 5 + ((10 : ℤ) * v 6 + ((18 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (9 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_9 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-4 : ℤ) * v 0 + ((4 : ℤ) * v 1 + ((4 : ℤ) * v 2 + ((12 : ℤ) * v 3 + ((4 : ℤ) * v 4 + ((12 : ℤ) * v 5 + ((12 : ℤ) * v 6 + ((20 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (10 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b3_layer_10 v bit join (fun i hi => stable i (hfx i hi))
    change (20 : ℤ) ≤ ((-2 : ℤ) * v 0 + ((6 : ℤ) * v 1 + ((6 : ℤ) * v 2 + ((14 : ℤ) * v 3 + ((6 : ℤ) * v 4 + ((14 : ℤ) * v 5 + ((14 : ℤ) * v 6 + ((22 : ℤ) * v 7 + 0))))))))
    linarith only [cert]

private lemma m13_b4_has3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,15] : List ℕ), v i = 1) :
    (-20 : ℤ) ≤ (-26 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-22 : ℤ) * v 8 + (-12 : ℤ) * v 9 + (-12 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-12 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (8 : ℤ) * v 15 := by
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
  have bad : (-26 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-22 : ℤ) * v 8 + (-12 : ℤ) * v 9 + (-12 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-12 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (8 : ℤ) * v 15 ≤ (-21 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 26 * (high 0) + 16 * hrow1 + 16 * hrow2 + 6 * hrow3 + 16 * hrow4 + 6 * hrow5 + 6 * hrow6 + 4 * hrow7 + 22 * hrow8 + 12 * hrow9 + 12 * hrow10 + 2 * (high 11) + 12 * hrow12 + 2 * (high 13) + 2 * (high 14) + 8 * hrow15
  omega

private lemma m13_b4_has3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-20 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (14 : ℤ) * v 15 := by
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
  have bad : (-20 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (14 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 20 * hrow0 + 10 * hrow1 + 10 * hrow2 + 10 * hrow3 + 10 * (low 7) + 16 * hrow5 + 6 * hrow6 + 6 * hrow7 + 4 * (low 11) + 6 * hrow9 + 4 * (low 13) + 4 * (low 14) + 14 * hrow12
  omega

private lemma m13_b4_has3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (16 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (16 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination bad + 18 * hrow0 + 8 * hrow1 + 8 * hrow2 + 2 * (low 3) + 8 * hrow4 + 2 * (low 5) + 2 * (low 6) + 12 * (low 7) + 14 * hrow8 + 4 * hrow9 + 4 * hrow10 + 6 * (low 11) + 4 * hrow12 + 6 * (low 13) + 6 * (low 14) + 16 * hrow15
  omega

private lemma m13_b4_has3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (18 : ℤ) * v 15 := by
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
  have bad : (-16 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (18 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-16 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 6 * hrow1 + 6 * hrow2 + 4 * (low 3) + 6 * hrow4 + 4 * (low 5) + 4 * (low 6) + 14 * (low 7) + 12 * hrow8 + 7 * (low 11) + 7 * (low 13) + 7 * (low 14) + 18 * hrow12 + hrow13 + hrow14 + hrow15
  omega

private lemma m13_b4_has3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (10 : ℤ) * v 11 + (0 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (20 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow7 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow8 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow9 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow10 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  have hrow11 : v 6 + v 8 - v 14 ≤ 1 := _join 6 8
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (10 : ℤ) * v 11 + (0 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (20 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 6 * (low 3) + 6 * (low 5) + 16 * (low 6) + 4 * (low 7) + 10 * (low 11) + 10 * (low 13) + 20 * hrow7 + 4 * hrow8 + 4 * hrow9 + 4 * hrow10 + 10 * hrow11
  omega

private lemma m13_b4_has3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (8 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (18 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (12 : ℤ) * v 11 + (2 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (22 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow9 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow10 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow11 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow12 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  have hrow13 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow14 : v 3 + v 8 - v 11 ≤ 1 := _join 3 8
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (8 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (8 : ℤ) * v 5 + (8 : ℤ) * v 6 + (18 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (12 : ℤ) * v 11 + (2 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (22 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 14 * (low 3) + 8 * (low 5) + 8 * (low 6) + 2 * (low 7) + 2 * (low 10) + 6 * (low 11) + 2 * (low 12) + 12 * (low 13) + 12 * (low 14) + 22 * hrow9 + 12 * hrow10 + 2 * hrow11 + 2 * hrow12 + 2 * hrow13 + 6 * hrow14
  omega

private lemma m13_b4_has3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (10 : ℤ) * v 3 + (0 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (20 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (14 : ℤ) * v 11 + (4 : ℤ) * v 12 + (14 : ℤ) * v 13 + (14 : ℤ) * v 14 + (24 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow11 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow12 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (10 : ℤ) * v 3 + (0 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (20 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (14 : ℤ) * v 11 + (4 : ℤ) * v 12 + (14 : ℤ) * v 13 + (14 : ℤ) * v 14 + (24 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-19 : ℤ) := by
    linear_combination bad + 10 * (low 3) + 10 * (low 5) + 10 * (low 6) + 10 * (low 7) + 6 * (high 8) + 4 * (low 9) + 4 * (low 10) + 14 * (low 11) + 4 * (low 12) + 14 * (low 13) + 14 * (low 14) + 24 * hrow11 + 10 * hrow12
  omega

private lemma m13_b4_has3_layer_9 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (20 : ℤ) ≤ (-8 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (12 : ℤ) * v 3 + (2 : ℤ) * v 4 + (12 : ℤ) * v 5 + (12 : ℤ) * v 6 + (22 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (16 : ℤ) * v 11 + (6 : ℤ) * v 12 + (16 : ℤ) * v 13 + (16 : ℤ) * v 14 + (26 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow14 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow15 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (12 : ℤ) * v 3 + (2 : ℤ) * v 4 + (12 : ℤ) * v 5 + (12 : ℤ) * v 6 + (22 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (16 : ℤ) * v 11 + (6 : ℤ) * v 12 + (16 : ℤ) * v 13 + (16 : ℤ) * v 14 + (26 : ℤ) * v 15 ≤ (19 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-3 : ℤ) := by
    linear_combination bad + 2 * (low 1) + 2 * (low 2) + 12 * (low 3) + 2 * (low 4) + 12 * (low 5) + 12 * (low 6) + 14 * (low 7) + 4 * (high 8) + 6 * (low 9) + 6 * (low 10) + 16 * (low 11) + 6 * (low 12) + 16 * (low 13) + 16 * (low 14) + 26 * hrow14 + 8 * hrow15
  omega

private lemma fiber_m13_b4_has3 (k : ℕ) (hk : k ≤ 9) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 7 ≤ k + U.card) :
    (if k = 0 then -20 else if k = 9 then 20 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * ((U ∩ univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)).card : ℤ) + 4 * (U.card : ℤ) + 2 * (k : ℤ) - 26) := by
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
      rcases h with hi | ⟨hk0, hi0 | his⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
      · exact his ▸ h7D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 7) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 16, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) := by decide +kernel
  have hsub : ∀ i ∈ List.range 16, ((d i ∩ univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 16).map (fun i => (6 * ((d i ∩ univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)).card : ℤ) + 4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 26) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 16).map (fun i => (6 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) + 4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 26) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi, hsub i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have hfx : ∀ i ∈ ([0,7,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_0 v bit join force7 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-20 : ℤ) ≤ ((-26 : ℤ) * v 0 + ((-16 : ℤ) * v 1 + ((-16 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-16 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-22 : ℤ) * v 8 + ((-12 : ℤ) * v 9 + ((-12 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-12 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 3 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_3 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-20 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((-16 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((14 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 4 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_4 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((16 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 5 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_5 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((14 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((18 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 6 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_6 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((16 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((20 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_7 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((8 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((8 : ℤ) * v 5 + ((8 : ℤ) * v 6 + ((18 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((12 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((12 : ℤ) * v 13 + ((12 : ℤ) * v 14 + ((22 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (8 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_8 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((10 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((10 : ℤ) * v 5 + ((10 : ℤ) * v 6 + ((20 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((14 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((14 : ℤ) * v 13 + ((14 : ℤ) * v 14 + ((24 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (9 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b4_has3_layer_9 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (20 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((12 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((12 : ℤ) * v 5 + ((12 : ℤ) * v 6 + ((22 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((6 : ℤ) * v 9 + ((6 : ℤ) * v 10 + ((16 : ℤ) * v 11 + ((6 : ℤ) * v 12 + ((16 : ℤ) * v 13 + ((16 : ℤ) * v 14 + ((26 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m13_b4_no3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15] : List ℕ), v i = 1) :
    (-18 : ℤ) ≤ (-21 : ℤ) * v 0 + (-15 : ℤ) * v 1 + (-15 : ℤ) * v 2 + (-9 : ℤ) * v 3 + (-15 : ℤ) * v 4 + (-9 : ℤ) * v 5 + (-9 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-15 : ℤ) * v 8 + (-9 : ℤ) * v 9 + (-9 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (3 : ℤ) * v 15 := by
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
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-21 : ℤ) * v 0 + (-15 : ℤ) * v 1 + (-15 : ℤ) * v 2 + (-9 : ℤ) * v 3 + (-15 : ℤ) * v 4 + (-9 : ℤ) * v 5 + (-9 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-15 : ℤ) * v 8 + (-9 : ℤ) * v 9 + (-9 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (3 : ℤ) * v 15 ≤ (-19 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 21 * (high 0) + 15 * hrow1 + 15 * hrow2 + 9 * hrow3 + 15 * hrow4 + 9 * hrow5 + 9 * hrow6 + 3 * hrow7 + 15 * hrow8 + 9 * hrow9 + 9 * hrow10 + 3 * hrow11 + 9 * hrow12 + 3 * hrow13 + 3 * hrow14 + 3 * hrow15
  omega

private lemma m13_b4_no3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 := by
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
  have bad : (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 15 * hrow0 + 9 * hrow1 + 9 * hrow2 + 3 * hrow3 + 9 * hrow4 + 3 * hrow5 + 3 * hrow6 + 3 * (low 7) + 9 * hrow8 + 3 * hrow9 + 3 * hrow10 + 3 * (low 11) + 3 * hrow12 + 3 * (low 13) + 3 * (low 14) + 9 * hrow15
  omega

private lemma m13_b4_no3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 := by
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
  have bad : (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-12 : ℤ) := by
    linear_combination bad + 13 * hrow0 + 7 * hrow1 + 7 * hrow2 + hrow3 + 7 * hrow4 + hrow5 + hrow6 + 5 * (low 7) + 7 * hrow8 + hrow9 + hrow10 + 5 * (low 11) + hrow12 + 5 * (low 13) + 5 * (low 14) + 11 * hrow15
  omega

private lemma m13_b4_no3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (13 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (13 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-14 : ℤ) := by
    linear_combination bad + 11 * hrow0 + 5 * hrow1 + 5 * hrow2 + (low 3) + 5 * hrow4 + (low 5) + (low 6) + 7 * (low 7) + 5 * hrow8 + (low 9) + (low 10) + 7 * (low 11) + (low 12) + 7 * (low 13) + 7 * (low 14) + 13 * hrow15
  omega

private lemma m13_b4_no3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (9 : ℤ) * v 11 + (3 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (15 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow9 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow10 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow11 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (9 : ℤ) * v 11 + (3 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (15 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 9 * hrow0 + 3 * (low 3) + 3 * (low 5) + 9 * (low 7) + 3 * (low 10) + 9 * (low 11) + 3 * (low 12) + 9 * (low 13) + 9 * (low 14) + 15 * hrow9 + 3 * hrow10 + 3 * hrow11
  omega

private lemma m13_b4_no3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (11 : ℤ) * v 11 + (5 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (17 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow11 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow12 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow13 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (11 : ℤ) * v 11 + (5 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (17 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 7 * (high 0) + 5 * (low 3) + 5 * (low 5) + 4 * (low 6) + 11 * (low 7) + 4 * (low 9) + 5 * (low 10) + 11 * (low 11) + 5 * (low 12) + 11 * (low 13) + 11 * (low 14) + 17 * hrow11 + hrow12 + hrow13
  omega

private lemma m13_b4_no3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 + (1 : ℤ) * v 8 + (7 : ℤ) * v 9 + (7 : ℤ) * v 10 + (13 : ℤ) * v 11 + (7 : ℤ) * v 12 + (13 : ℤ) * v 13 + (13 : ℤ) * v 14 + (19 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 + (1 : ℤ) * v 8 + (7 : ℤ) * v 9 + (7 : ℤ) * v 10 + (13 : ℤ) * v 11 + (7 : ℤ) * v 12 + (13 : ℤ) * v 13 + (13 : ℤ) * v 14 + (19 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 5 * (high 0) + (low 1) + (low 2) + 7 * (low 3) + (low 4) + 7 * (low 5) + 7 * (low 6) + 13 * (low 7) + (low 8) + 7 * (low 9) + 7 * (low 10) + 13 * (low 11) + 7 * (low 12) + 13 * (low 13) + 13 * (low 14) + 19 * hrow15
  omega

private lemma m13_b4_no3_layer_9 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (18 : ℤ) ≤ (-3 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (9 : ℤ) * v 3 + (3 : ℤ) * v 4 + (9 : ℤ) * v 5 + (9 : ℤ) * v 6 + (15 : ℤ) * v 7 + (3 : ℤ) * v 8 + (9 : ℤ) * v 9 + (9 : ℤ) * v 10 + (15 : ℤ) * v 11 + (9 : ℤ) * v 12 + (15 : ℤ) * v 13 + (15 : ℤ) * v 14 + (21 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-3 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (9 : ℤ) * v 3 + (3 : ℤ) * v 4 + (9 : ℤ) * v 5 + (9 : ℤ) * v 6 + (15 : ℤ) * v 7 + (3 : ℤ) * v 8 + (9 : ℤ) * v 9 + (9 : ℤ) * v 10 + (15 : ℤ) * v 11 + (9 : ℤ) * v 12 + (15 : ℤ) * v 13 + (15 : ℤ) * v 14 + (21 : ℤ) * v 15 ≤ (17 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 3 * (high 0) + 3 * (low 1) + 3 * (low 2) + 9 * (low 3) + 3 * (low 4) + 9 * (low 5) + 9 * (low 6) + 15 * (low 7) + 3 * (low 8) + 9 * (low 9) + 9 * (low 10) + 15 * (low 11) + 9 * (low 12) + 15 * (low 13) + 15 * (low 14) + 21 * hrow15
  omega

private lemma fiber_m13_b4_no3 (k : ℕ) (hk : k ≤ 9) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 4 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 7 ≤ k + U.card) :
    (if k = 0 then -18 else if k = 9 then 18 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 21) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi0⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 7) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 16, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 16).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 21) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 16).map (fun i => (6 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 21) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 0 < (d i).card ∧ (d i).card < 4 := by decide +kernel
    have hfx : ∀ i ∈ ([0,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-18 : ℤ) ≤ ((-21 : ℤ) * v 0 + ((-15 : ℤ) * v 1 + ((-15 : ℤ) * v 2 + ((-9 : ℤ) * v 3 + ((-15 : ℤ) * v 4 + ((-9 : ℤ) * v 5 + ((-9 : ℤ) * v 6 + ((-3 : ℤ) * v 7 + ((-15 : ℤ) * v 8 + ((-9 : ℤ) * v 9 + ((-9 : ℤ) * v 10 + ((-3 : ℤ) * v 11 + ((-9 : ℤ) * v 12 + ((-3 : ℤ) * v 13 + ((-3 : ℤ) * v 14 + ((3 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 3 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((9 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 4 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((11 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 5 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_5 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((7 : ℤ) * v 14 + ((13 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 6 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_6 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((9 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((3 : ℤ) * v 10 + ((9 : ℤ) * v 11 + ((3 : ℤ) * v 12 + ((9 : ℤ) * v 13 + ((9 : ℤ) * v 14 + ((15 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (7 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((11 : ℤ) * v 7 + ((-1 : ℤ) * v 8 + ((5 : ℤ) * v 9 + ((5 : ℤ) * v 10 + ((11 : ℤ) * v 11 + ((5 : ℤ) * v 12 + ((11 : ℤ) * v 13 + ((11 : ℤ) * v 14 + ((17 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (8 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_8 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((1 : ℤ) * v 1 + ((1 : ℤ) * v 2 + ((7 : ℤ) * v 3 + ((1 : ℤ) * v 4 + ((7 : ℤ) * v 5 + ((7 : ℤ) * v 6 + ((13 : ℤ) * v 7 + ((1 : ℤ) * v 8 + ((7 : ℤ) * v 9 + ((7 : ℤ) * v 10 + ((13 : ℤ) * v 11 + ((7 : ℤ) * v 12 + ((13 : ℤ) * v 13 + ((13 : ℤ) * v 14 + ((19 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (9 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b4_no3_layer_9 v bit join (fun i hi => stable i (hfx i hi))
    change (18 : ℤ) ≤ ((-3 : ℤ) * v 0 + ((3 : ℤ) * v 1 + ((3 : ℤ) * v 2 + ((9 : ℤ) * v 3 + ((3 : ℤ) * v 4 + ((9 : ℤ) * v 5 + ((9 : ℤ) * v 6 + ((15 : ℤ) * v 7 + ((3 : ℤ) * v 8 + ((9 : ℤ) * v 9 + ((9 : ℤ) * v 10 + ((15 : ℤ) * v 11 + ((9 : ℤ) * v 12 + ((15 : ℤ) * v 13 + ((15 : ℤ) * v 14 + ((21 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m13_b5_has3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,31] : List ℕ), v i = 1) :
    (-23 : ℤ) ≤ (-34 : ℤ) * v 0 + (-22 : ℤ) * v 1 + (-22 : ℤ) * v 2 + (-10 : ℤ) * v 3 + (-22 : ℤ) * v 4 + (-10 : ℤ) * v 5 + (-10 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-26 : ℤ) * v 8 + (-14 : ℤ) * v 9 + (-14 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-14 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-26 : ℤ) * v 16 + (-14 : ℤ) * v 17 + (-14 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-14 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-18 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (6 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (18 : ℤ) * v 31 := by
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
  have hrow13 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow14 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow15 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow16 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow18 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow22 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow23 : v 11 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 11)
  have hrow24 : v 13 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 13)
  have hrow25 : v 14 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 14)
  have hrow26 : v 19 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 19)
  have hrow27 : v 21 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 21)
  have hrow28 : v 22 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 22)
  have hrow29 : v 25 + v 26 - v 27 ≤ 1 := _join 25 26
  have hrow30 : v 25 + v 28 - v 29 ≤ 1 := _join 25 28
  have hrow31 : v 26 + v 28 - v 30 ≤ 1 := _join 26 28
  by_contra! hfail
  have bad : (-34 : ℤ) * v 0 + (-22 : ℤ) * v 1 + (-22 : ℤ) * v 2 + (-10 : ℤ) * v 3 + (-22 : ℤ) * v 4 + (-10 : ℤ) * v 5 + (-10 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-26 : ℤ) * v 8 + (-14 : ℤ) * v 9 + (-14 : ℤ) * v 10 + (-2 : ℤ) * v 11 + (-14 : ℤ) * v 12 + (-2 : ℤ) * v 13 + (-2 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-26 : ℤ) * v 16 + (-14 : ℤ) * v 17 + (-14 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-14 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-18 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (6 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (18 : ℤ) * v 31 ≤ (-24 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 34 * (high 0) + 22 * hrow1 + 22 * hrow2 + 10 * hrow3 + 22 * hrow4 + 10 * hrow5 + 10 * hrow6 + 2 * hrow7 + 26 * hrow8 + 14 * hrow9 + 14 * hrow10 + 14 * hrow11 + 4 * (low 15) + 26 * hrow13 + 14 * hrow14 + 14 * hrow15 + 14 * hrow16 + 4 * (low 23) + 18 * hrow18 + 3 * (low 27) + 3 * (low 29) + 3 * (low 30) + 18 * hrow22 + 2 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * hrow27 + 2 * hrow28 + 3 * hrow29 + 3 * hrow30 + 3 * hrow31
  omega

private lemma m13_b5_has3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-30 : ℤ) * v 0 + (-18 : ℤ) * v 1 + (-18 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-18 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-22 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-22 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (14 : ℤ) * v 23 + (-14 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (10 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (22 : ℤ) * v 31 := by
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
  have hrow25 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow26 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow28 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-30 : ℤ) * v 0 + (-18 : ℤ) * v 1 + (-18 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-18 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-22 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-22 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (14 : ℤ) * v 23 + (-14 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (10 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (22 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-23 : ℤ) := by
    linear_combination bad + 30 * hrow0 + 18 * hrow1 + 18 * hrow2 + 6 * hrow3 + 18 * hrow4 + 6 * hrow5 + 6 * hrow6 + 6 * (low 7) + 22 * hrow8 + 10 * hrow9 + 10 * hrow10 + 2 * (low 11) + 10 * hrow12 + 2 * (low 13) + 2 * (low 14) + 14 * (low 15) + 22 * hrow16 + 10 * hrow17 + 10 * hrow18 + 2 * (low 19) + 10 * hrow20 + 2 * (low 21) + 2 * (low 22) + 14 * (low 23) + 14 * hrow24 + 2 * hrow25 + 2 * hrow26 + 10 * (low 27) + 2 * hrow28 + 10 * (low 29) + 10 * (low 30) + 22 * hrow31
  omega

private lemma m13_b5_has3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-28 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-20 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-20 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (16 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (12 : ℤ) * v 27 + (0 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (24 : ℤ) * v 31 := by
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
  have bad : (-28 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-20 : ℤ) * v 8 + (-8 : ℤ) * v 9 + (-8 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-8 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-20 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (16 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (12 : ℤ) * v 27 + (0 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (24 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-25 : ℤ) := by
    linear_combination bad + 28 * hrow0 + 16 * hrow1 + 16 * hrow2 + 4 * hrow3 + 16 * hrow4 + 4 * hrow5 + 4 * hrow6 + 8 * (low 7) + 20 * hrow8 + 8 * hrow9 + 8 * hrow10 + 4 * (low 11) + 8 * hrow12 + 4 * (low 13) + 4 * (low 14) + 16 * (low 15) + 20 * hrow16 + 8 * hrow17 + 8 * hrow18 + 4 * (low 19) + 8 * hrow20 + 4 * (low 21) + 4 * (low 22) + 16 * (low 23) + 12 * hrow24 + 12 * (low 27) + 12 * (low 29) + 12 * (low 30) + 24 * hrow28
  omega

private lemma m13_b5_has3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-26 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (6 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (18 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (14 : ℤ) * v 27 + (2 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (26 : ℤ) * v 31 := by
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
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-26 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-18 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (6 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (6 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (18 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (14 : ℤ) * v 27 + (2 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (26 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-27 : ℤ) := by
    linear_combination bad + 26 * hrow0 + 14 * hrow1 + 14 * hrow2 + 2 * hrow3 + 14 * hrow4 + 2 * hrow5 + 2 * hrow6 + 10 * (low 7) + 18 * hrow8 + 6 * hrow9 + 6 * hrow10 + 6 * (low 11) + 6 * hrow12 + 6 * (low 13) + 6 * (low 14) + 18 * (low 15) + 18 * hrow16 + 6 * hrow17 + 6 * hrow18 + 6 * (low 19) + 6 * hrow20 + 6 * (low 21) + 6 * (low 22) + 18 * (low 23) + 10 * hrow24 + 2 * (low 25) + 2 * (low 26) + 14 * (low 27) + 2 * (low 28) + 14 * (low 29) + 14 * (low 30) + 26 * hrow31
  omega

private lemma m13_b5_has3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-24 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (20 : ℤ) * v 15 + (-16 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (20 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (16 : ℤ) * v 27 + (4 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (28 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow19 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow20 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 9)
  have hrow21 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow22 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow23 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  have hrow24 : v 10 + v 24 - v 26 ≤ 1 := _join 10 24
  have hrow25 : v 12 + v 24 - v 28 ≤ 1 := _join 12 24
  by_contra! hfail
  have bad : (-24 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (12 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (20 : ℤ) * v 15 + (-16 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (20 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (16 : ℤ) * v 27 + (4 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (28 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-21 : ℤ) := by
    linear_combination bad + 24 * hrow0 + 12 * hrow1 + 12 * hrow2 + 12 * hrow3 + 12 * (low 7) + 16 * hrow5 + 8 * (low 11) + 8 * (low 13) + 8 * (low 14) + 16 * (low 15) + 16 * hrow10 + 8 * (low 19) + 8 * (low 21) + 8 * (low 22) + 8 * (low 23) + 4 * (low 25) + 16 * (low 27) + 16 * (low 29) + 16 * (low 30) + 28 * hrow19 + 4 * hrow20 + 4 * hrow21 + 4 * hrow22 + 4 * hrow23 + 4 * hrow24 + 4 * hrow25
  omega

private lemma m13_b5_has3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-22 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (10 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (22 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (10 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (22 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (18 : ℤ) * v 27 + (6 : ℤ) * v 28 + (18 : ℤ) * v 29 + (18 : ℤ) * v 30 + (30 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow15 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow16 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow17 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  have hrow18 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow19 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 9)
  have hrow20 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 10)
  have hrow21 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 12)
  have hrow22 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow23 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 17)
  have hrow24 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 18)
  have hrow25 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 20)
  have hrow26 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow27 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow28 : v 1 + v 24 - v 25 ≤ 1 := _join 1 24
  have hrow29 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-22 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (14 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (10 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (22 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (10 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (22 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (18 : ℤ) * v 27 + (6 : ℤ) * v 28 + (18 : ℤ) * v 29 + (18 : ℤ) * v 30 + (30 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-20 : ℤ) := by
    linear_combination bad + 22 * hrow0 + (low 6) + 10 * (low 11) + 10 * (low 13) + 10 * (low 14) + 2 * (low 15) + 10 * (low 19) + 10 * (low 21) + 10 * (low 22) + 2 * (low 23) + 6 * (low 26) + 18 * (low 27) + 6 * (low 28) + 18 * (low 29) + 18 * (low 30) + 30 * hrow15 + 7 * hrow16 + 7 * hrow17 + 14 * hrow18 + 2 * hrow19 + 2 * hrow20 + 2 * hrow21 + 14 * hrow22 + 2 * hrow23 + 2 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * hrow27 + 6 * hrow28 + hrow29
  omega

private lemma m13_b5_has3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-20 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (12 : ℤ) * v 11 + (0 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (24 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (12 : ℤ) * v 19 + (0 : ℤ) * v 20 + (12 : ℤ) * v 21 + (12 : ℤ) * v 22 + (24 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (20 : ℤ) * v 27 + (8 : ℤ) * v 28 + (20 : ℤ) * v 29 + (20 : ℤ) * v 30 + (32 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow16 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow17 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow18 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow19 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow20 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow21 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow22 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow23 : v 2 + v 24 - v 26 ≤ 1 := _join 2 24
  have hrow24 : v 4 + v 24 - v 28 ≤ 1 := _join 4 24
  by_contra! hfail
  have bad : (-20 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (16 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (12 : ℤ) * v 11 + (0 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (24 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (12 : ℤ) * v 19 + (0 : ℤ) * v 20 + (12 : ℤ) * v 21 + (12 : ℤ) * v 22 + (24 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (20 : ℤ) * v 27 + (8 : ℤ) * v 28 + (20 : ℤ) * v 29 + (20 : ℤ) * v 30 + (32 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 4 * (high 0) + 2 * (low 6) + 12 * (low 11) + 12 * (low 13) + 12 * (low 14) + 12 * (low 15) + 12 * (low 19) + 12 * (low 21) + 12 * (low 22) + 12 * (low 23) + 8 * (low 25) + 6 * (low 26) + 20 * (low 27) + 6 * (low 28) + 20 * (low 29) + 20 * (low 30) + 32 * hrow16 + 16 * hrow17 + 12 * hrow18 + 12 * hrow19 + 4 * hrow20 + 4 * hrow21 + 2 * hrow22 + 2 * hrow23 + 2 * hrow24
  omega

private lemma m13_b5_has3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (23 : ℤ) ≤ (-18 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (18 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (14 : ℤ) * v 11 + (2 : ℤ) * v 12 + (14 : ℤ) * v 13 + (14 : ℤ) * v 14 + (26 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (14 : ℤ) * v 19 + (2 : ℤ) * v 20 + (14 : ℤ) * v 21 + (14 : ℤ) * v 22 + (26 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (10 : ℤ) * v 25 + (10 : ℤ) * v 26 + (22 : ℤ) * v 27 + (10 : ℤ) * v 28 + (22 : ℤ) * v 29 + (22 : ℤ) * v 30 + (34 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow23 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow24 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow25 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force7 8)
  have hrow26 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force7 16)
  have hrow27 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow28 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow29 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow30 : v 4 + v 24 - v 28 ≤ 1 := _join 4 24
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (6 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (18 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (14 : ℤ) * v 11 + (2 : ℤ) * v 12 + (14 : ℤ) * v 13 + (14 : ℤ) * v 14 + (26 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (14 : ℤ) * v 19 + (2 : ℤ) * v 20 + (14 : ℤ) * v 21 + (14 : ℤ) * v 22 + (26 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (10 : ℤ) * v 25 + (10 : ℤ) * v 26 + (22 : ℤ) * v 27 + (10 : ℤ) * v 28 + (22 : ℤ) * v 29 + (22 : ℤ) * v 30 + (34 : ℤ) * v 31 ≤ (22 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-2 : ℤ) := by
    linear_combination bad + 2 * (low 3) + 4 * (low 5) + 4 * (low 6) + 2 * (low 9) + 2 * (low 10) + 14 * (low 11) + 2 * (low 12) + 14 * (low 13) + 14 * (low 14) + 16 * (low 15) + 2 * (low 17) + 2 * (low 18) + 14 * (low 19) + 2 * (low 20) + 14 * (low 21) + 14 * (low 22) + 16 * (low 23) + 10 * (low 25) + 10 * (low 26) + 22 * (low 27) + 8 * (low 28) + 22 * (low 29) + 22 * (low 30) + 34 * hrow23 + 18 * hrow24 + 10 * hrow25 + 10 * hrow26 + 4 * hrow27 + 2 * hrow28 + 2 * hrow29 + 2 * hrow30
  omega

private lemma fiber_m13_b5_has3 (k : ℕ) (hk : k ≤ 8) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 7 ≤ k + U.card) :
    (if k = 0 then -23 else if k = 8 then 23 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * ((U ∩ univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).card : ℤ) + 8 * (U.card : ℤ) + 2 * (k : ℤ) - 34) := by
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
      rcases h with hi | ⟨hk0, hi0 | his⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
      · exact his ▸ h7D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 7) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hsub : ∀ i ∈ List.range 32, ((d i ∩ univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (4 * ((d i ∩ univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)).card : ℤ) + 8 * ((d i).card : ℤ) + 2 * (k : ℤ) - 34) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0)) + 8 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 34) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi, hsub i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have hfx : ∀ i ∈ ([0,7,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_0 v bit join force7 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-23 : ℤ) ≤ ((-34 : ℤ) * v 0 + ((-22 : ℤ) * v 1 + ((-22 : ℤ) * v 2 + ((-10 : ℤ) * v 3 + ((-22 : ℤ) * v 4 + ((-10 : ℤ) * v 5 + ((-10 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-26 : ℤ) * v 8 + ((-14 : ℤ) * v 9 + ((-14 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-14 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-26 : ℤ) * v 16 + ((-14 : ℤ) * v 17 + ((-14 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-14 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-18 : ℤ) * v 24 + ((-6 : ℤ) * v 25 + ((-6 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((-6 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((18 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 2 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_2 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-30 : ℤ) * v 0 + ((-18 : ℤ) * v 1 + ((-18 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-18 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-22 : ℤ) * v 8 + ((-10 : ℤ) * v 9 + ((-10 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-10 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((14 : ℤ) * v 15 + ((-22 : ℤ) * v 16 + ((-10 : ℤ) * v 17 + ((-10 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-10 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((14 : ℤ) * v 23 + ((-14 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((22 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 3 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_3 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-28 : ℤ) * v 0 + ((-16 : ℤ) * v 1 + ((-16 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-16 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-20 : ℤ) * v 8 + ((-8 : ℤ) * v 9 + ((-8 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-8 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((16 : ℤ) * v 15 + ((-20 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((16 : ℤ) * v 23 + ((-12 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((24 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 4 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_4 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-26 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((-18 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((18 : ℤ) * v 15 + ((-18 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((18 : ℤ) * v 23 + ((-10 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((14 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((14 : ℤ) * v 29 + ((14 : ℤ) * v 30 + ((26 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 5 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_5 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-24 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((-16 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((20 : ℤ) * v 15 + ((-16 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((20 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((16 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((16 : ℤ) * v 29 + ((16 : ℤ) * v 30 + ((28 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 6 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_6 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-22 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((14 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((22 : ℤ) * v 15 + ((-14 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((10 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((10 : ℤ) * v 21 + ((10 : ℤ) * v 22 + ((22 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((18 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((18 : ℤ) * v 29 + ((18 : ℤ) * v 30 + ((30 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_7 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-20 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((16 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((12 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((12 : ℤ) * v 13 + ((12 : ℤ) * v 14 + ((24 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((12 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((12 : ℤ) * v 21 + ((12 : ℤ) * v 22 + ((24 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((20 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((20 : ℤ) * v 29 + ((20 : ℤ) * v 30 + ((32 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (8 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m13_b5_has3_layer_8 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (23 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((18 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((14 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((14 : ℤ) * v 13 + ((14 : ℤ) * v 14 + ((26 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((14 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((14 : ℤ) * v 21 + ((14 : ℤ) * v 22 + ((26 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((10 : ℤ) * v 25 + ((10 : ℤ) * v 26 + ((22 : ℤ) * v 27 + ((10 : ℤ) * v 28 + ((22 : ℤ) * v 29 + ((22 : ℤ) * v 30 + ((34 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m13_b5_has4_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15,31] : List ℕ), v i = 1) :
    (-14 : ℤ) ≤ (-22 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-10 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-10 : ℤ) * v 5 + (-10 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (2 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-12 : ℤ) * v 17 + (-12 : ℤ) * v 18 + (-6 : ℤ) * v 19 + (-12 : ℤ) * v 20 + (-6 : ℤ) * v 21 + (-6 : ℤ) * v 22 + (0 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (0 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (0 : ℤ) * v 29 + (0 : ℤ) * v 30 + (6 : ℤ) * v 31 := by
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
  have hrow15 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow16 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow17 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow18 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow19 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow20 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow21 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow22 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow23 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow24 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow25 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow26 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow27 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-22 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-10 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-10 : ℤ) * v 5 + (-10 : ℤ) * v 6 + (-4 : ℤ) * v 7 + (-16 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-4 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-4 : ℤ) * v 13 + (-4 : ℤ) * v 14 + (2 : ℤ) * v 15 + (-18 : ℤ) * v 16 + (-12 : ℤ) * v 17 + (-12 : ℤ) * v 18 + (-6 : ℤ) * v 19 + (-12 : ℤ) * v 20 + (-6 : ℤ) * v 21 + (-6 : ℤ) * v 22 + (0 : ℤ) * v 23 + (-12 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (0 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (0 : ℤ) * v 29 + (0 : ℤ) * v 30 + (6 : ℤ) * v 31 ≤ (-15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 22 * (high 0) + 16 * hrow1 + 16 * hrow2 + 10 * hrow3 + 16 * hrow4 + 10 * hrow5 + 10 * hrow6 + 4 * hrow7 + 16 * hrow8 + 10 * hrow9 + 10 * hrow10 + 4 * hrow11 + 10 * hrow12 + 4 * hrow13 + 4 * hrow14 + 2 * hrow15 + 18 * hrow16 + 12 * hrow17 + 12 * hrow18 + 6 * hrow19 + 12 * hrow20 + 6 * hrow21 + 6 * hrow22 + 12 * hrow23 + 6 * hrow24 + 6 * hrow25 + 6 * hrow26 + 6 * hrow27
  omega

private lemma m13_b5_has4_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (10 : ℤ) * v 31 := by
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
  have hrow15 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow16 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow17 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow18 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow20 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow21 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow22 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow24 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow27 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-8 : ℤ) * v 17 + (-8 : ℤ) * v 18 + (-2 : ℤ) * v 19 + (-8 : ℤ) * v 20 + (-2 : ℤ) * v 21 + (-2 : ℤ) * v 22 + (4 : ℤ) * v 23 + (-8 : ℤ) * v 24 + (-2 : ℤ) * v 25 + (-2 : ℤ) * v 26 + (4 : ℤ) * v 27 + (-2 : ℤ) * v 28 + (4 : ℤ) * v 29 + (4 : ℤ) * v 30 + (10 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 18 * hrow0 + 12 * hrow1 + 12 * hrow2 + 6 * hrow3 + 12 * hrow4 + 6 * hrow5 + 6 * hrow6 + 12 * hrow7 + 6 * hrow8 + 6 * hrow9 + 6 * hrow10 + 6 * (low 15) + 14 * hrow12 + 8 * hrow13 + 8 * hrow14 + 2 * hrow15 + 8 * hrow16 + 2 * hrow17 + 2 * hrow18 + 4 * (low 23) + 8 * hrow20 + 2 * hrow21 + 2 * hrow22 + 4 * (low 27) + 2 * hrow24 + 4 * (low 29) + 4 * (low 30) + 10 * hrow27
  omega

private lemma m13_b5_has4_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (6 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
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
  have hrow19 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow21 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow25 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-12 : ℤ) * v 16 + (-6 : ℤ) * v 17 + (-6 : ℤ) * v 18 + (0 : ℤ) * v 19 + (-6 : ℤ) * v 20 + (0 : ℤ) * v 21 + (0 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-6 : ℤ) * v 24 + (0 : ℤ) * v 25 + (0 : ℤ) * v 26 + (6 : ℤ) * v 27 + (0 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 16 * hrow0 + 10 * hrow1 + 10 * hrow2 + 4 * hrow3 + 10 * hrow4 + 4 * hrow5 + 4 * hrow6 + 2 * (low 7) + 10 * hrow8 + 4 * hrow9 + 4 * hrow10 + 2 * (low 11) + 4 * hrow12 + 2 * (low 13) + 2 * (low 14) + 8 * (low 15) + 12 * hrow16 + 6 * hrow17 + 6 * hrow18 + 6 * hrow19 + 6 * (low 23) + 6 * hrow21 + 6 * (low 27) + 6 * (low 29) + 6 * (low 30) + 12 * hrow25
  omega

private lemma m13_b5_has4_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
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
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-10 : ℤ) * v 16 + (-4 : ℤ) * v 17 + (-4 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-4 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (8 : ℤ) * v 23 + (-4 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (8 : ℤ) * v 27 + (2 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-15 : ℤ) := by
    linear_combination bad + 14 * hrow0 + 8 * hrow1 + 8 * hrow2 + 2 * hrow3 + 8 * hrow4 + 2 * hrow5 + 2 * hrow6 + 4 * (low 7) + 8 * hrow8 + 2 * hrow9 + 2 * hrow10 + 4 * (low 11) + 2 * hrow12 + 4 * (low 13) + 4 * (low 14) + 10 * (low 15) + 10 * hrow16 + 4 * hrow17 + 4 * hrow18 + 2 * (low 19) + 4 * hrow20 + 2 * (low 21) + 2 * (low 22) + 8 * (low 23) + 4 * hrow24 + 2 * (low 25) + 2 * (low 26) + 8 * (low 27) + 2 * (low 28) + 8 * (low 29) + 8 * (low 30) + 14 * hrow31
  omega

private lemma m13_b5_has4_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (10 : ℤ) * v 27 + (4 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow21 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow22 : v 17 + v 24 - v 25 ≤ 1 := _join 17 24
  have hrow23 : v 18 + v 20 - v 22 ≤ 1 := _join 18 20
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 + (-8 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (4 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (10 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (10 : ℤ) * v 27 + (4 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 12 * hrow0 + 6 * hrow1 + 6 * hrow2 + 6 * hrow3 + 6 * (low 7) + 6 * hrow5 + 6 * (low 11) + 6 * (low 13) + 6 * (low 14) + 12 * (low 15) + 8 * hrow10 + 4 * (low 19) + 4 * (low 21) + 2 * (low 22) + 10 * (low 23) + 2 * (low 25) + 4 * (low 26) + 10 * (low 27) + 4 * (low 28) + 10 * (low 29) + 10 * (low 30) + 16 * hrow21 + 2 * hrow22 + 2 * hrow23
  omega

private lemma m13_b5_has4_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (6 : ℤ) * v 19 + (0 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (12 : ℤ) * v 23 + (0 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (12 : ℤ) * v 27 + (6 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (18 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow20 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow21 : v 1 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 1)
  have hrow22 : v 2 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 2)
  have hrow23 : v 4 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 4)
  have hrow24 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 8)
  have hrow25 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow26 : v 10 + v 16 - v 26 ≤ 1 := _join 10 16
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (6 : ℤ) * v 19 + (0 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (12 : ℤ) * v 23 + (0 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (12 : ℤ) * v 27 + (6 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (18 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-12 : ℤ) := by
    linear_combination bad + 10 * hrow0 + 2 * (low 3) + 2 * (low 5) + 2 * (low 6) + 8 * (low 7) + 2 * (low 9) + 8 * (low 10) + 8 * (low 11) + (low 12) + 8 * (low 13) + 8 * (low 14) + 6 * (low 19) + 6 * (low 21) + 6 * (low 22) + 12 * (low 23) + 6 * (low 25) + 12 * (low 27) + 6 * (low 28) + 12 * (low 29) + 12 * (low 30) + 18 * hrow20 + 4 * hrow21 + 4 * hrow22 + 3 * hrow23 + 3 * hrow24 + hrow25 + 6 * hrow26
  omega

private lemma m13_b5_has4_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (10 : ℤ) * v 11 + (4 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (14 : ℤ) * v 23 + (2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (14 : ℤ) * v 27 + (8 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (20 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow23 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow24 : v 0 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 0)
  have hrow25 : v 1 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 1)
  have hrow26 : v 2 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 2)
  have hrow27 : v 4 + v 16 - v 20 ≤ 1 := _join 4 16
  have hrow28 : v 8 + v 16 - v 24 ≤ 1 := _join 8 16
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (10 : ℤ) * v 11 + (4 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (16 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (8 : ℤ) * v 19 + (2 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (14 : ℤ) * v 23 + (2 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (14 : ℤ) * v 27 + (8 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (20 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination bad + 4 * (low 3) + 4 * (low 5) + 4 * (low 6) + 10 * (low 7) + 4 * (low 9) + 4 * (low 10) + 10 * (low 11) + 4 * (low 12) + 10 * (low 13) + 10 * (low 14) + 4 * (low 15) + 2 * (low 17) + 2 * (low 18) + 8 * (low 19) + 8 * (low 21) + 8 * (low 22) + 14 * (low 23) + 8 * (low 25) + 8 * (low 26) + 14 * (low 27) + 8 * (low 28) + 14 * (low 29) + 14 * (low 30) + 20 * hrow23 + 8 * hrow24 + 2 * hrow25 + 2 * hrow26 + 2 * hrow27 + 2 * hrow28
  omega

private lemma m13_b5_has4_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (14 : ℤ) ≤ (-6 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (6 : ℤ) * v 3 + (0 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (12 : ℤ) * v 7 + (0 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (12 : ℤ) * v 11 + (6 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (10 : ℤ) * v 19 + (4 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (16 : ℤ) * v 23 + (4 : ℤ) * v 24 + (10 : ℤ) * v 25 + (10 : ℤ) * v 26 + (16 : ℤ) * v 27 + (10 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (22 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow26 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow27 : v 0 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 0)
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (6 : ℤ) * v 3 + (0 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (12 : ℤ) * v 7 + (0 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (12 : ℤ) * v 11 + (6 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (18 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (10 : ℤ) * v 19 + (4 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (16 : ℤ) * v 23 + (4 : ℤ) * v 24 + (10 : ℤ) * v 25 + (10 : ℤ) * v 26 + (16 : ℤ) * v 27 + (10 : ℤ) * v 28 + (16 : ℤ) * v 29 + (16 : ℤ) * v 30 + (22 : ℤ) * v 31 ≤ (13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 6 * (low 3) + 6 * (low 5) + 6 * (low 6) + 12 * (low 7) + 6 * (low 9) + 6 * (low 10) + 12 * (low 11) + 6 * (low 12) + 12 * (low 13) + 12 * (low 14) + 12 * (low 15) + 2 * (high 16) + 4 * (low 17) + 4 * (low 18) + 10 * (low 19) + 4 * (low 20) + 10 * (low 21) + 10 * (low 22) + 16 * (low 23) + 4 * (low 24) + 10 * (low 25) + 10 * (low 26) + 16 * (low 27) + 10 * (low 28) + 16 * (low 29) + 16 * (low 30) + 22 * hrow26 + 6 * hrow27
  omega

private lemma fiber_m13_b5_has4 (k : ℕ) (hk : k ≤ 8) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (gen15 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 4 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 7 ≤ k + U.card) :
    (if k = 0 then -14 else if k = 8 then 14 else 0 : ℤ) ≤
      ∑ U ∈ D, (2 * ((U ∩ univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)).card : ℤ) + 4 * (U.card : ℤ) + 2 * (k : ℤ) - 22) := by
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
      rcases h with hi | ⟨hk0, hi0 | his⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
      · exact his ▸ h15D hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 7) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hsub : ∀ i ∈ List.range 32, ((d i ∩ univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (2 * ((d i ∩ univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)).card : ℤ) + 4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 22) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (2 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0)) + 4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 22) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi, hsub i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 0 < (d i).card ∧ (d i).card < 4 := by decide +kernel
    have hfx : ∀ i ∈ ([0,15,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_0 v bit join force15 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-14 : ℤ) ≤ ((-22 : ℤ) * v 0 + ((-16 : ℤ) * v 1 + ((-16 : ℤ) * v 2 + ((-10 : ℤ) * v 3 + ((-16 : ℤ) * v 4 + ((-10 : ℤ) * v 5 + ((-10 : ℤ) * v 6 + ((-4 : ℤ) * v 7 + ((-16 : ℤ) * v 8 + ((-10 : ℤ) * v 9 + ((-10 : ℤ) * v 10 + ((-4 : ℤ) * v 11 + ((-10 : ℤ) * v 12 + ((-4 : ℤ) * v 13 + ((-4 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-18 : ℤ) * v 16 + ((-12 : ℤ) * v 17 + ((-12 : ℤ) * v 18 + ((-6 : ℤ) * v 19 + ((-12 : ℤ) * v 20 + ((-6 : ℤ) * v 21 + ((-6 : ℤ) * v 22 + ((0 : ℤ) * v 23 + ((-12 : ℤ) * v 24 + ((-6 : ℤ) * v 25 + ((-6 : ℤ) * v 26 + ((0 : ℤ) * v 27 + ((-6 : ℤ) * v 28 + ((0 : ℤ) * v 29 + ((0 : ℤ) * v 30 + ((6 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 2 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_2 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-14 : ℤ) * v 16 + ((-8 : ℤ) * v 17 + ((-8 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-8 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((4 : ℤ) * v 23 + ((-8 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((10 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 3 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_3 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-12 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 4 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_4 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 5 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_5 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 6 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_6 v bit join force15 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((14 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((0 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((18 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_7 v bit join force15 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((16 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((14 : ℤ) * v 23 + ((2 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((14 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((14 : ℤ) * v 29 + ((14 : ℤ) * v 30 + ((20 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (8 = 0 ∧ (d i = ∅ ∨ i = 15)) := by decide +kernel
    have cert := m13_b5_has4_layer_8 v bit join force15 (fun i hi => stable i (hfx i hi))
    change (14 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((0 : ℤ) * v 8 + ((6 : ℤ) * v 9 + ((6 : ℤ) * v 10 + ((12 : ℤ) * v 11 + ((6 : ℤ) * v 12 + ((12 : ℤ) * v 13 + ((12 : ℤ) * v 14 + ((18 : ℤ) * v 15 + ((-2 : ℤ) * v 16 + ((4 : ℤ) * v 17 + ((4 : ℤ) * v 18 + ((10 : ℤ) * v 19 + ((4 : ℤ) * v 20 + ((10 : ℤ) * v 21 + ((10 : ℤ) * v 22 + ((16 : ℤ) * v 23 + ((4 : ℤ) * v 24 + ((10 : ℤ) * v 25 + ((10 : ℤ) * v 26 + ((16 : ℤ) * v 27 + ((10 : ℤ) * v 28 + ((16 : ℤ) * v 29 + ((16 : ℤ) * v 30 + ((22 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m13_b5_only5_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,31] : List ℕ), v i = 1) :
    (-16 : ℤ) ≤ (-18 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-10 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-10 : ℤ) * v 5 + (-10 : ℤ) * v 6 + (-6 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-6 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-6 : ℤ) * v 13 + (-6 : ℤ) * v 14 + (-2 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (-6 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (-6 : ℤ) * v 21 + (-6 : ℤ) * v 22 + (-2 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (-2 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (-2 : ℤ) * v 29 + (-2 : ℤ) * v 30 + (2 : ℤ) * v 31 := by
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
  have hrow15 : v 15 ≤ 0 := (_small 15 (by decide +kernel)).le
  have hrow16 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow17 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow18 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow19 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow20 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow21 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow22 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow23 : v 23 ≤ 0 := (_small 23 (by decide +kernel)).le
  have hrow24 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow25 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow26 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow27 : v 27 ≤ 0 := (_small 27 (by decide +kernel)).le
  have hrow28 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow29 : v 29 ≤ 0 := (_small 29 (by decide +kernel)).le
  have hrow30 : v 30 ≤ 0 := (_small 30 (by decide +kernel)).le
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-14 : ℤ) * v 1 + (-14 : ℤ) * v 2 + (-10 : ℤ) * v 3 + (-14 : ℤ) * v 4 + (-10 : ℤ) * v 5 + (-10 : ℤ) * v 6 + (-6 : ℤ) * v 7 + (-14 : ℤ) * v 8 + (-10 : ℤ) * v 9 + (-10 : ℤ) * v 10 + (-6 : ℤ) * v 11 + (-10 : ℤ) * v 12 + (-6 : ℤ) * v 13 + (-6 : ℤ) * v 14 + (-2 : ℤ) * v 15 + (-14 : ℤ) * v 16 + (-10 : ℤ) * v 17 + (-10 : ℤ) * v 18 + (-6 : ℤ) * v 19 + (-10 : ℤ) * v 20 + (-6 : ℤ) * v 21 + (-6 : ℤ) * v 22 + (-2 : ℤ) * v 23 + (-10 : ℤ) * v 24 + (-6 : ℤ) * v 25 + (-6 : ℤ) * v 26 + (-2 : ℤ) * v 27 + (-6 : ℤ) * v 28 + (-2 : ℤ) * v 29 + (-2 : ℤ) * v 30 + (2 : ℤ) * v 31 ≤ (-17 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 18 * (high 0) + 14 * hrow1 + 14 * hrow2 + 10 * hrow3 + 14 * hrow4 + 10 * hrow5 + 10 * hrow6 + 6 * hrow7 + 14 * hrow8 + 10 * hrow9 + 10 * hrow10 + 6 * hrow11 + 10 * hrow12 + 6 * hrow13 + 6 * hrow14 + 2 * hrow15 + 14 * hrow16 + 10 * hrow17 + 10 * hrow18 + 6 * hrow19 + 10 * hrow20 + 6 * hrow21 + 6 * hrow22 + 2 * hrow23 + 10 * hrow24 + 6 * hrow25 + 6 * hrow26 + 2 * hrow27 + 6 * hrow28 + 2 * hrow29 + 2 * hrow30 + 2 * hrow31
  omega

private lemma m13_b5_only5_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), v i = 0)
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

private lemma m13_b5_only5_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), v i = 0)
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

private lemma m13_b5_only5_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (10 : ℤ) * v 31 := by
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
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (6 : ℤ) * v 15 + (-6 : ℤ) * v 16 + (-2 : ℤ) * v 17 + (-2 : ℤ) * v 18 + (2 : ℤ) * v 19 + (-2 : ℤ) * v 20 + (2 : ℤ) * v 21 + (2 : ℤ) * v 22 + (6 : ℤ) * v 23 + (-2 : ℤ) * v 24 + (2 : ℤ) * v 25 + (2 : ℤ) * v 26 + (6 : ℤ) * v 27 + (2 : ℤ) * v 28 + (6 : ℤ) * v 29 + (6 : ℤ) * v 30 + (10 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 10 * hrow0 + 6 * hrow1 + 6 * hrow2 + 2 * hrow3 + 6 * hrow4 + 2 * hrow5 + 2 * hrow6 + 2 * (low 7) + 6 * hrow8 + 2 * hrow9 + 2 * hrow10 + 2 * (low 11) + 2 * hrow12 + 2 * (low 13) + 2 * (low 14) + 6 * (low 15) + 6 * hrow16 + 2 * hrow17 + 2 * hrow18 + 2 * (low 19) + 2 * hrow20 + 2 * (low 21) + 2 * (low 22) + 6 * (low 23) + 2 * hrow24 + 2 * (low 25) + 2 * (low 26) + 6 * (low 27) + 2 * (low 28) + 6 * (low 29) + 6 * (low 30) + 10 * hrow31
  omega

private lemma m13_b5_only5_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (4 : ℤ) * v 19 + (0 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (8 : ℤ) * v 23 + (0 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (8 : ℤ) * v 27 + (4 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (12 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow21 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (4 : ℤ) * v 11 + (0 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (8 : ℤ) * v 15 + (-4 : ℤ) * v 16 + (0 : ℤ) * v 17 + (0 : ℤ) * v 18 + (4 : ℤ) * v 19 + (0 : ℤ) * v 20 + (4 : ℤ) * v 21 + (4 : ℤ) * v 22 + (8 : ℤ) * v 23 + (0 : ℤ) * v 24 + (4 : ℤ) * v 25 + (4 : ℤ) * v 26 + (8 : ℤ) * v 27 + (4 : ℤ) * v 28 + (8 : ℤ) * v 29 + (8 : ℤ) * v 30 + (12 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 8 * hrow0 + 4 * hrow1 + 4 * hrow2 + 4 * hrow3 + 4 * (low 7) + 4 * hrow5 + 4 * (low 11) + 4 * (low 13) + 4 * (low 14) + 8 * (low 15) + 4 * hrow10 + 4 * (low 19) + 4 * (low 21) + 4 * (low 22) + 8 * (low 23) + 4 * (low 25) + 4 * (low 26) + 8 * (low 27) + 4 * (low 28) + 8 * (low 29) + 8 * (low 30) + 12 * hrow21
  omega

private lemma m13_b5_only5_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (10 : ℤ) * v 23 + (2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (10 : ℤ) * v 27 + (6 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (14 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow25 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow26 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow27 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow28 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow29 : v 4 + v 16 - v 20 ≤ 1 := _join 4 16
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (6 : ℤ) * v 11 + (2 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (10 : ℤ) * v 15 + (-2 : ℤ) * v 16 + (2 : ℤ) * v 17 + (2 : ℤ) * v 18 + (6 : ℤ) * v 19 + (2 : ℤ) * v 20 + (6 : ℤ) * v 21 + (6 : ℤ) * v 22 + (10 : ℤ) * v 23 + (2 : ℤ) * v 24 + (6 : ℤ) * v 25 + (6 : ℤ) * v 26 + (10 : ℤ) * v 27 + (6 : ℤ) * v 28 + (10 : ℤ) * v 29 + (10 : ℤ) * v 30 + (14 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 6 * hrow0 + (low 3) + 2 * (low 5) + 2 * (low 6) + 6 * (low 7) + (low 9) + (low 10) + 6 * (low 11) + 2 * (low 12) + 6 * (low 13) + 6 * (low 14) + 10 * (low 15) + 2 * (low 17) + 2 * (low 18) + 6 * (low 19) + 6 * (low 21) + 6 * (low 22) + 10 * (low 23) + 2 * (low 24) + 6 * (low 25) + 6 * (low 26) + 10 * (low 27) + 6 * (low 28) + 10 * (low 29) + 10 * (low 30) + 14 * hrow25 + hrow26 + hrow27 + hrow28 + 2 * hrow29
  omega

private lemma m13_b5_only5_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 + (0 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (12 : ℤ) * v 23 + (4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (12 : ℤ) * v 27 + (8 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (16 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow26 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-4 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (4 : ℤ) * v 3 + (0 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (8 : ℤ) * v 7 + (0 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (8 : ℤ) * v 11 + (4 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (12 : ℤ) * v 15 + (0 : ℤ) * v 16 + (4 : ℤ) * v 17 + (4 : ℤ) * v 18 + (8 : ℤ) * v 19 + (4 : ℤ) * v 20 + (8 : ℤ) * v 21 + (8 : ℤ) * v 22 + (12 : ℤ) * v 23 + (4 : ℤ) * v 24 + (8 : ℤ) * v 25 + (8 : ℤ) * v 26 + (12 : ℤ) * v 27 + (8 : ℤ) * v 28 + (12 : ℤ) * v 29 + (12 : ℤ) * v 30 + (16 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 4 * (high 0) + 4 * (low 3) + 4 * (low 5) + 4 * (low 6) + 8 * (low 7) + 4 * (low 9) + 4 * (low 10) + 8 * (low 11) + 4 * (low 12) + 8 * (low 13) + 8 * (low 14) + 12 * (low 15) + 4 * (low 17) + 4 * (low 18) + 8 * (low 19) + 4 * (low 20) + 8 * (low 21) + 8 * (low 22) + 12 * (low 23) + 4 * (low 24) + 8 * (low 25) + 8 * (low 26) + 12 * (low 27) + 8 * (low 28) + 12 * (low 29) + 12 * (low 30) + 16 * hrow26
  omega

private lemma m13_b5_only5_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (16 : ℤ) ≤ (-2 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (10 : ℤ) * v 7 + (2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (10 : ℤ) * v 11 + (6 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (14 : ℤ) * v 15 + (2 : ℤ) * v 16 + (6 : ℤ) * v 17 + (6 : ℤ) * v 18 + (10 : ℤ) * v 19 + (6 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (14 : ℤ) * v 23 + (6 : ℤ) * v 24 + (10 : ℤ) * v 25 + (10 : ℤ) * v 26 + (14 : ℤ) * v 27 + (10 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (18 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow31 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-2 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (6 : ℤ) * v 3 + (2 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (10 : ℤ) * v 7 + (2 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (10 : ℤ) * v 11 + (6 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (14 : ℤ) * v 15 + (2 : ℤ) * v 16 + (6 : ℤ) * v 17 + (6 : ℤ) * v 18 + (10 : ℤ) * v 19 + (6 : ℤ) * v 20 + (10 : ℤ) * v 21 + (10 : ℤ) * v 22 + (14 : ℤ) * v 23 + (6 : ℤ) * v 24 + (10 : ℤ) * v 25 + (10 : ℤ) * v 26 + (14 : ℤ) * v 27 + (10 : ℤ) * v 28 + (14 : ℤ) * v 29 + (14 : ℤ) * v 30 + (18 : ℤ) * v 31 ≤ (15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 2 * (high 0) + 2 * (low 1) + 2 * (low 2) + 6 * (low 3) + 2 * (low 4) + 6 * (low 5) + 6 * (low 6) + 10 * (low 7) + 2 * (low 8) + 6 * (low 9) + 6 * (low 10) + 10 * (low 11) + 6 * (low 12) + 10 * (low 13) + 10 * (low 14) + 14 * (low 15) + 2 * (low 16) + 6 * (low 17) + 6 * (low 18) + 10 * (low 19) + 6 * (low 20) + 10 * (low 21) + 10 * (low 22) + 14 * (low 23) + 6 * (low 24) + 10 * (low 25) + 10 * (low 26) + 14 * (low 27) + 10 * (low 28) + 14 * (low 29) + 14 * (low 30) + 18 * hrow31
  omega

private lemma fiber_m13_b5_only5 (k : ℕ) (hk : k ≤ 8) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (full : univ ∈ D)
    (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 5 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 7 ≤ k + U.card) :
    (if k = 0 then -16 else if k = 8 then 16 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 18) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi0⟩
      · exact hi ▸ full
      · exact hi0 ▸ zero hk0
    simp [v, hD]
  have exclude0 (hk0 : k = 0) (i : ℕ) (bad : 0 < (d i).card ∧ (d i).card < 5) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := minSize0 hk0 _ h
      omega
    simp [v, hn]
  have excludePos (hkp : 0 < k) (i : ℕ) (bad : k + (d i).card < 7) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      have sz := outSize hkp _ h
      omega
    simp [v, hn]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hpop : ∀ i ∈ List.range 32, ((d i).card : ℤ) = ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) := by decide +kernel
  have hmap_eq : (List.range 32).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 18) * (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i => (4 * ((if i.testBit 0 then (1 : ℤ) else 0) + (if i.testBit 1 then (1 : ℤ) else 0) + (if i.testBit 2 then (1 : ℤ) else 0) + (if i.testBit 3 then (1 : ℤ) else 0) + (if i.testBit 4 then (1 : ℤ) else 0)) + 2 * (k : ℤ) - 18) * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hpop i hi]
  rw [hmap_eq]
  interval_cases k
  · have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 0 < (d i).card ∧ (d i).card < 5 := by decide +kernel
    have hfx : ∀ i ∈ ([0,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-16 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-14 : ℤ) * v 1 + ((-14 : ℤ) * v 2 + ((-10 : ℤ) * v 3 + ((-14 : ℤ) * v 4 + ((-10 : ℤ) * v 5 + ((-10 : ℤ) * v 6 + ((-6 : ℤ) * v 7 + ((-14 : ℤ) * v 8 + ((-10 : ℤ) * v 9 + ((-10 : ℤ) * v 10 + ((-6 : ℤ) * v 11 + ((-10 : ℤ) * v 12 + ((-6 : ℤ) * v 13 + ((-6 : ℤ) * v 14 + ((-2 : ℤ) * v 15 + ((-14 : ℤ) * v 16 + ((-10 : ℤ) * v 17 + ((-10 : ℤ) * v 18 + ((-6 : ℤ) * v 19 + ((-10 : ℤ) * v 20 + ((-6 : ℤ) * v 21 + ((-6 : ℤ) * v 22 + ((-2 : ℤ) * v 23 + ((-10 : ℤ) * v 24 + ((-6 : ℤ) * v 25 + ((-6 : ℤ) * v 26 + ((-2 : ℤ) * v 27 + ((-6 : ℤ) * v 28 + ((-2 : ℤ) * v 29 + ((-2 : ℤ) * v 30 + ((2 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hbad := outSize (by omega) univ full
    rw [card_univ, Fintype.card_fin] at hbad
    omega
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] : List ℕ), 2 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_2 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((-2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((-2 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((-2 : ℤ) * v 13 + ((-2 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-6 : ℤ) * v 17 + ((-6 : ℤ) * v 18 + ((-2 : ℤ) * v 19 + ((-6 : ℤ) * v 20 + ((-2 : ℤ) * v 21 + ((-2 : ℤ) * v 22 + ((2 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((-2 : ℤ) * v 25 + ((-2 : ℤ) * v 26 + ((2 : ℤ) * v 27 + ((-2 : ℤ) * v 28 + ((2 : ℤ) * v 29 + ((2 : ℤ) * v 30 + ((6 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28] : List ℕ), 3 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((4 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-4 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((4 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((8 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24] : List ℕ), 4 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((6 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((10 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0,1,2,4,8,16] : List ℕ), 5 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_5 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((0 : ℤ) * v 17 + ((0 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((0 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((4 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((0 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((4 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((4 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hsm : ∀ i ∈ ([0] : List ℕ), 6 + (d i).card < 7 := by decide +kernel
    have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_6 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-2 : ℤ) * v 16 + ((2 : ℤ) * v 17 + ((2 : ℤ) * v 18 + ((6 : ℤ) * v 19 + ((2 : ℤ) * v 20 + ((6 : ℤ) * v 21 + ((6 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((2 : ℤ) * v 24 + ((6 : ℤ) * v 25 + ((6 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((6 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((10 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (7 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-4 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((0 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((12 : ℤ) * v 15 + ((0 : ℤ) * v 16 + ((4 : ℤ) * v 17 + ((4 : ℤ) * v 18 + ((8 : ℤ) * v 19 + ((4 : ℤ) * v 20 + ((8 : ℤ) * v 21 + ((8 : ℤ) * v 22 + ((12 : ℤ) * v 23 + ((4 : ℤ) * v 24 + ((8 : ℤ) * v 25 + ((8 : ℤ) * v 26 + ((12 : ℤ) * v 27 + ((8 : ℤ) * v 28 + ((12 : ℤ) * v 29 + ((12 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (8 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m13_b5_only5_layer_8 v bit join (fun i hi => stable i (hfx i hi))
    change (16 : ℤ) ≤ ((-2 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((2 : ℤ) * v 8 + ((6 : ℤ) * v 9 + ((6 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((6 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((14 : ℤ) * v 15 + ((2 : ℤ) * v 16 + ((6 : ℤ) * v 17 + ((6 : ℤ) * v 18 + ((10 : ℤ) * v 19 + ((6 : ℤ) * v 20 + ((10 : ℤ) * v 21 + ((10 : ℤ) * v 22 + ((14 : ℤ) * v 23 + ((6 : ℤ) * v 24 + ((10 : ℤ) * v 25 + ((10 : ℤ) * v 26 + ((14 : ℤ) * v 27 + ((10 : ℤ) * v 28 + ((14 : ℤ) * v 29 + ((14 : ℤ) * v 30 + ((18 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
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

private lemma run_split_mask_case {m b min0 outMin : ℕ} (F : Finset (Finset (Fin m)))
    (e : Fin b ↪ Fin m) (mask cMask δ wr wo W off : ℕ)
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hBF : univ.map e ∈ F)
    (hmin0 : ∀ X ∈ F, X.Nonempty → min0 ≤ X.card)
    (hout : ∀ X ∈ F, ¬ X ⊆ univ.map e → outMin ≤ X.card)
    (hT0card : (univ.filter (fun a : Fin b => mask.testBit a.val)).card = cMask)
    (hW : cMask * δ + b * wr + (m - b) * wo = W)
    (hbm : b < m)
    (hWpos : 0 < W)
    (hfiber : ∀ (k : ℕ), k ≤ m - b → ∀ (D : Finset (Finset (Fin b))),
      (∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) → univ ∈ D → (k = 0 → ∅ ∈ D) →
      (∀ H : Finset (Fin b), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      (k = 0 → ∀ U ∈ D, U.card = 0 ∨ min0 ≤ U.card) →
      (0 < k → ∀ U ∈ D, outMin ≤ k + U.card) →
      (if k = 0 then -(off : ℤ) else if k = m - b then (off : ℤ) else 0) ≤
        ∑ U ∈ D, ((2 * δ : ℕ) * ((U ∩ univ.filter (fun a : Fin b => mask.testBit a.val)).card : ℤ) +
          (2 * wr : ℕ) * (U.card : ℤ) + (2 * wo : ℕ) * (k : ℤ) - (W : ℤ))) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  let B := (univ : Finset (Fin b)).map e
  let T₀ := univ.filter (fun a : Fin b => mask.testBit a.val)
  let T := T₀.map e
  have hTB : T ⊆ B := map_subset_map.mpr (subset_univ _)
  let w (i : Fin m) : ℕ := (if i ∈ T then δ else 0) + (if i ∈ B then wr else wo)
  have hw_sum (X : Finset (Fin m)) :
      (∑ i ∈ X, w i) = δ * (X ∩ T).card + wr * (X ∩ B).card + wo * (X \ B).card := by
    dsimp [w]
    rw [sum_add_distrib, weight_sum X T δ 0, weight_sum X B wr wo]
    ring
  have hBcard : B.card = b := by simp [B]
  have hTcard : T.card = cMask := by dsimp [T]; rw [card_map, hT0card]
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
      · rintro ⟨⟨a, haU, rfl⟩, ⟨b1, hbT, hab⟩⟩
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

private lemma prove_m12_eq5 (F : Finset (Finset (Fin 12)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hsup : ((F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 5)).biUnion id).card = 5) :
    ∃ i : Fin 12, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  let G := F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 5)
  let B := G.biUnion id
  change B.card = 5 at hsup
  have hGne : G.Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    dsimp [B] at hsup
    rw [hno] at hsup
    simp at hsup
  have hBF : B ∈ F := biUnion_mem huc (filter_subset _ _) hGne
  have hout : ∀ X ∈ F, ¬ X ⊆ B → 6 ≤ X.card := by
    intro X hXF hnot
    have hXne : X.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      exact hnot (hno ▸ empty_subset B)
    have h3 := hmin3 X hXF hXne
    have hne5 : ¬ (3 ≤ X.card ∧ X.card ≤ 5) := fun hc =>
      hnot (fun x hx => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hXF, hc⟩, hx⟩)
    omega
  by_cases h3 : ∃ T ∈ F, T.card = 3
  · obtain ⟨T, hTF, hT3⟩ := h3
    have hTB : T ⊆ B := fun x hx =>
      mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, by omega⟩, hx⟩
    obtain ⟨e, heB, heT⟩ := sub3_in_5_coords T B hTB hT3 hsup
    exact run_split_mask_case (min0 := 3) (outMin := 6) F e 7 3 2 3 1 28 21 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by decide +kernel) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD fix sm0 smP => by
        simpa using fiber_m12_b5_has3 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
  · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
      intro A hAF hAne
      have h3le := hmin3 A hAF hAne
      have hne3 : A.card ≠ 3 := fun hc => h3 ⟨A, hAF, hc⟩
      omega
    by_cases h4 : ∃ T ∈ F, T.card = 4
    · obtain ⟨T, hTF, hT4⟩ := h4
      have hTB : T ⊆ B := fun x hx =>
        mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, by omega⟩, hx⟩
      obtain ⟨e, heB, heT⟩ := sub4_in_5_coords T B hTB hT4 hsup
      exact run_split_mask_case (min0 := 4) (outMin := 6) F e 15 4 1 2 1 21 11 hempty huniv huc
        (heB.symm ▸ hBF) hmin4 (by simpa [heB] using hout) (by decide +kernel) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD fix sm0 smP => by
          simpa using fiber_m12_b5_has4 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
    · have hmin5 : ∀ A ∈ F, A.Nonempty → 5 ≤ A.card := by
        intro A hAF hAne
        have h4le := hmin4 A hAF hAne
        have hne4 : A.card ≠ 4 := fun hc => h4 ⟨A, hAF, hc⟩
        omega
      obtain ⟨e, heB⟩ := coordinates B hsup
      exact run_uniform_case (min0 := 5) (outMin := 6) F e 2 1 17 14 hempty huniv huc
        (heB.symm ▸ hBF) hmin5 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD _ sm0 smP => by
          simpa using fiber_m12_b5_only5 k hk D uc topD zD sm0 smP)

private lemma prove_m13_le5 (F : Finset (Finset (Fin 13)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hex : ∃ S ∈ F, 3 ≤ S.card ∧ S.card ≤ 6)
    (hsup : ((F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 6)).biUnion id).card ≤ 5) :
    ∃ i : Fin 13, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨S, hSF, hS36⟩ := hex
  let G := F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 6)
  let B := G.biUnion id
  have hSG : S ∈ G := mem_filter.mpr ⟨hSF, hS36⟩
  have hSB : S ⊆ B := fun x hx => mem_biUnion.mpr ⟨S, hSG, hx⟩
  have hBF : B ∈ F := biUnion_mem huc (filter_subset _ _) ⟨S, hSG⟩
  have hBge3 : 3 ≤ B.card := hS36.1.trans (card_le_card hSB)
  have hout : ∀ X ∈ F, ¬ X ⊆ B → 7 ≤ X.card := by
    intro X hXF hnot
    have hXne : X.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      exact hnot (hno ▸ empty_subset B)
    have h3 := hmin3 X hXF hXne
    have hne6 : ¬ (3 ≤ X.card ∧ X.card ≤ 6) := fun hc =>
      hnot (fun x hx => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hXF, hc⟩, hx⟩)
    omega
  change B.card ≤ 5 at hsup
  rcases (show B.card = 3 ∨ B.card = 4 ∨ B.card = 5 by omega) with hB3 | hB4 | hB5
  · obtain ⟨e, heB⟩ := coordinates B hB3
    exact run_uniform_case (min0 := 3) (outMin := 7) F e 4 1 22 20 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD _ sm0 smP => by
        simpa using fiber_m13_b3 k hk D uc topD zD sm0 smP)
  · by_cases h3 : ∃ T ∈ F, T.card = 3
    · obtain ⟨T, hTF, hT3⟩ := h3
      have hTB : T ⊆ B := fun x hx =>
        mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, by omega⟩, hx⟩
      obtain ⟨e, heB, heT⟩ := sub3_in_4_coords T B hTB hT3 hB4
      exact run_split_mask_case (min0 := 3) (outMin := 7) F e 7 3 3 2 1 26 20 hempty huniv huc
        (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by decide +kernel) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD fix sm0 smP => by
          simpa using fiber_m13_b4_has3 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
    · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
        intro A hAF hAne
        have h3le := hmin3 A hAF hAne
        have hne3 : A.card ≠ 3 := fun hc => h3 ⟨A, hAF, hc⟩
        omega
      obtain ⟨e, heB⟩ := coordinates B hB4
      exact run_uniform_case (min0 := 4) (outMin := 7) F e 3 1 21 18 hempty huniv huc
        (heB.symm ▸ hBF) hmin4 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD _ sm0 smP => by
          simpa using fiber_m13_b4_no3 k hk D uc topD zD sm0 smP)
  · by_cases h3 : ∃ T ∈ F, T.card = 3
    · obtain ⟨T, hTF, hT3⟩ := h3
      have hTB : T ⊆ B := fun x hx =>
        mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, by omega⟩, hx⟩
      obtain ⟨e, heB, heT⟩ := sub3_in_5_coords T B hTB hT3 hB5
      exact run_split_mask_case (min0 := 3) (outMin := 7) F e 7 3 2 4 1 34 23 hempty huniv huc
        (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by decide +kernel) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD fix sm0 smP => by
          simpa using fiber_m13_b5_has3 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
    · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
        intro A hAF hAne
        have h3le := hmin3 A hAF hAne
        have hne3 : A.card ≠ 3 := fun hc => h3 ⟨A, hAF, hc⟩
        omega
      by_cases h4 : ∃ T ∈ F, T.card = 4
      · obtain ⟨T, hTF, hT4⟩ := h4
        have hTB : T ⊆ B := fun x hx =>
          mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, by omega⟩, hx⟩
        obtain ⟨e, heB, heT⟩ := sub4_in_5_coords T B hTB hT4 hB5
        exact run_split_mask_case (min0 := 4) (outMin := 7) F e 15 4 1 2 1 22 14 hempty huniv huc
          (heB.symm ▸ hBF) hmin4 (by simpa [heB] using hout) (by decide +kernel) (by omega) (by omega) (by omega)
          (fun k hk D uc topD zD fix sm0 smP => by
            simpa using fiber_m13_b5_has4 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
      · have hmin5 : ∀ A ∈ F, A.Nonempty → 5 ≤ A.card := by
          intro A hAF hAne
          have h4le := hmin4 A hAF hAne
          have hne4 : A.card ≠ 4 := fun hc => h4 ⟨A, hAF, hc⟩
          omega
        obtain ⟨e, heB⟩ := coordinates B hB5
        exact run_uniform_case (min0 := 5) (outMin := 7) F e 2 1 18 16 hempty huniv huc
          (heB.symm ▸ hBF) hmin5 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
          (fun k hk D uc topD zD _ sm0 smP => by
            simpa using fiber_m13_b5_only5 k hk D uc topD zD sm0 smP)

lemma prove_h2 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro m
  by_cases hm12 : m = 12
  · subst hm12
    intro F hempty huniv huc hmin3 hcases
    rcases hcases with ⟨_, hsup⟩ | ⟨hbad, _, _⟩
    · exact prove_m12_eq5 F hempty huniv huc hmin3 hsup
    · omega
  by_cases hm13 : m = 13
  · subst hm13
    intro F hempty huniv huc hmin3 hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨_, hex, hsup⟩
    · omega
    · exact prove_m13_le5 F hempty huniv huc hmin3 hex hsup
  intro F _ _ _ _ hcases
  rcases hcases with ⟨heq12, _⟩ | ⟨heq13, _, _⟩
  · exact (hm12 heq12).elim
  · exact (hm13 heq13).elim

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.prove_h2
