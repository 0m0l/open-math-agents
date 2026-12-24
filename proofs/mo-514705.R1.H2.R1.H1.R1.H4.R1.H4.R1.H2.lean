import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Small-generator union-support elimination on ten and eleven elements
(mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2).

* On Fin 10, if the union B of all three-element members of F has cardinality 3 or 4, assigning
  weights (7, 3) when B.card = 3 and (3, 1) when B.card = 4 yields nonnegative weighted excess on
  every interior outside fiber (where every member has size at least 4) and exact boundary balance.
* On Fin 11, if the union B of all three- and four-element members of F has cardinality 3 or 4,
  assigning weights (3, 1) when B contains a three-element member and (2, 1) when F has no
  three-element member yields nonnegative weighted excess on every interior outside fiber (where
  every member has size at least 5) and boundary balance.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2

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
  have hD1 : (B \ S).card = 1 := by
    rw [card_sdiff_of_subset hSB, hB4, hS3]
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

private lemma nonempty_full {c : ℕ} (D : Finset (Finset (Fin c))) (hne : D.Nonempty)
    (stable : ∀ U ∈ D, U ∪ univ ∈ D) : univ ∈ D := by
  obtain ⟨U, hu⟩ := hne
  simpa only [union_eq_right.mpr (subset_univ U)] using stable U hu

private lemma slice_support {m c min0 outMin : ℕ} (F : Finset (Finset (Fin m)))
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
    (∀ s : ℕ → ℤ, (∑ Y ∈ F.filter (fun Y => Y \ B = K), s (Y ∩ B).card) = ∑ U ∈ D, s U.card) := by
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
    apply sum_congr rfl
    intro U _
    rw [ins, card_map]

private lemma m10_b3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7] : List ℕ), v i = 1) :
    (-42 : ℤ) ≤ (-42 : ℤ) * v 0 + (-28 : ℤ) * v 1 + (-28 : ℤ) * v 2 + (-14 : ℤ) * v 3 + (-28 : ℤ) * v 4 + (-14 : ℤ) * v 5 + (-14 : ℤ) * v 6 + (0 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow1 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow2 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow3 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow4 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow5 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-42 : ℤ) * v 0 + (-28 : ℤ) * v 1 + (-28 : ℤ) * v 2 + (-14 : ℤ) * v 3 + (-28 : ℤ) * v 4 + (-14 : ℤ) * v 5 + (-14 : ℤ) * v 6 + (0 : ℤ) * v 7 ≤ (-43 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 42 * (high 0) + 28 * hrow0 + 28 * hrow1 + 14 * hrow2 + 28 * hrow3 + 14 * hrow4 + 14 * hrow5
  omega

private lemma m10_b3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-36 : ℤ) * v 0 + (-22 : ℤ) * v 1 + (-22 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-22 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (6 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-36 : ℤ) * v 0 + (-22 : ℤ) * v 1 + (-22 : ℤ) * v 2 + (-8 : ℤ) * v 3 + (-22 : ℤ) * v 4 + (-8 : ℤ) * v 5 + (-8 : ℤ) * v 6 + (6 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 6 * hrow0 + 36 * hrow1 + 22 * hrow2 + 22 * hrow3 + 8 * hrow4 + 22 * hrow5 + 8 * hrow6 + 8 * hrow7
  omega

private lemma m10_b3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-30 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (12 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-30 : ℤ) * v 0 + (-16 : ℤ) * v 1 + (-16 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-16 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (12 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 2 * (high 3) + 2 * (high 5) + 2 * (high 6) + 12 * hrow0 + 30 * hrow1 + 16 * hrow2 + 16 * hrow3 + 16 * hrow4
  omega

private lemma m10_b3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-24 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (18 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow3 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow4 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-24 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (18 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + (high 3) + (high 5) + (high 6) + 18 * hrow0 + 24 * hrow1 + 5 * hrow2 + 5 * hrow3 + 5 * hrow4
  omega

private lemma m10_b3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-18 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (10 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (24 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow2 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow3 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (10 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (10 : ℤ) * v 5 + (10 : ℤ) * v 6 + (24 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 18 * (high 0) + 8 * (low 3) + 8 * (low 5) + 8 * (low 6) + 24 * hrow0 + 2 * hrow1 + 2 * hrow2 + 2 * hrow3
  omega

private lemma m10_b3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (16 : ℤ) * v 3 + (2 : ℤ) * v 4 + (16 : ℤ) * v 5 + (16 : ℤ) * v 6 + (30 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (2 : ℤ) * v 1 + (2 : ℤ) * v 2 + (16 : ℤ) * v 3 + (2 : ℤ) * v 4 + (16 : ℤ) * v 5 + (16 : ℤ) * v 6 + (30 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-19 : ℤ) := by
    linear_combination bad + 12 * (high 0) + 2 * (low 1) + 2 * (low 2) + 16 * (low 3) + 2 * (low 4) + 16 * (low 5) + 16 * (low 6) + 30 * hrow0
  omega

private lemma m10_b3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + (8 : ℤ) * v 1 + (8 : ℤ) * v 2 + (22 : ℤ) * v 3 + (8 : ℤ) * v 4 + (22 : ℤ) * v 5 + (22 : ℤ) * v 6 + (36 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (8 : ℤ) * v 1 + (8 : ℤ) * v 2 + (22 : ℤ) * v 3 + (8 : ℤ) * v 4 + (22 : ℤ) * v 5 + (22 : ℤ) * v 6 + (36 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-31 : ℤ) := by
    linear_combination bad + 6 * (high 0) + 8 * (low 1) + 8 * (low 2) + 22 * (low 3) + 8 * (low 4) + 22 * (low 5) + 22 * (low 6) + 36 * hrow0
  omega

private lemma m10_b3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (42 : ℤ) ≤ (0 : ℤ) * v 0 + (14 : ℤ) * v 1 + (14 : ℤ) * v 2 + (28 : ℤ) * v 3 + (14 : ℤ) * v 4 + (28 : ℤ) * v 5 + (28 : ℤ) * v 6 + (42 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (0 : ℤ) * v 0 + (14 : ℤ) * v 1 + (14 : ℤ) * v 2 + (28 : ℤ) * v 3 + (14 : ℤ) * v 4 + (28 : ℤ) * v 5 + (28 : ℤ) * v 6 + (42 : ℤ) * v 7 ≤ (41 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 14 * (low 1) + 14 * (low 2) + 28 * (low 3) + 14 * (low 4) + 28 * (low 5) + 28 * (low 6) + 42 * hrow0
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m10_b3 (k : ℕ) (hk : k ≤ 7) (D : Finset (Finset (Fin 3)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 4 ≤ k + U.card) :
    (if k = 0 then -42 else if k = 7 then 42 else 0 : ℤ) ≤
      ∑ U ∈ D, (14 * (U.card : ℤ) + 6 * (k : ℤ) - 42) := by
  let d (i : ℕ) : Finset (Fin 3) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 3
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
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
  have all : ((List.range 8).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 8).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 8).map (fun i => (14 * ((d i).card : ℤ) + 6 * (k : ℤ) - 42) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m10_b3_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-42 : ℤ) ≤ ((-42 : ℤ) * v 0 + ((-28 : ℤ) * v 1 + ((-28 : ℤ) * v 2 + ((-14 : ℤ) * v 3 + ((-28 : ℤ) * v 4 + ((-14 : ℤ) * v 5 + ((-14 : ℤ) * v 6 + ((0 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (1 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), 1 + (d i).card < 4 := by decide +kernel
    have cert := m10_b3_layer_1 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-36 : ℤ) * v 0 + ((-22 : ℤ) * v 1 + ((-22 : ℤ) * v 2 + ((-8 : ℤ) * v 3 + ((-22 : ℤ) * v 4 + ((-8 : ℤ) * v 5 + ((-8 : ℤ) * v 6 + ((6 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4] : List ℕ), 2 + (d i).card < 4 := by decide +kernel
    have cert := m10_b3_layer_2 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-30 : ℤ) * v 0 + ((-16 : ℤ) * v 1 + ((-16 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-16 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((12 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 3 + (d i).card < 4 := by decide +kernel
    have cert := m10_b3_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-24 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((18 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m10_b3_layer_4 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((10 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((10 : ℤ) * v 5 + ((10 : ℤ) * v 6 + ((24 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m10_b3_layer_5 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((2 : ℤ) * v 1 + ((2 : ℤ) * v 2 + ((16 : ℤ) * v 3 + ((2 : ℤ) * v 4 + ((16 : ℤ) * v 5 + ((16 : ℤ) * v 6 + ((30 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m10_b3_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((8 : ℤ) * v 1 + ((8 : ℤ) * v 2 + ((22 : ℤ) * v 3 + ((8 : ℤ) * v 4 + ((22 : ℤ) * v 5 + ((22 : ℤ) * v 6 + ((36 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (7 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m10_b3_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (42 : ℤ) ≤ ((0 : ℤ) * v 0 + ((14 : ℤ) * v 1 + ((14 : ℤ) * v 2 + ((28 : ℤ) * v 3 + ((14 : ℤ) * v 4 + ((28 : ℤ) * v 5 + ((28 : ℤ) * v 6 + ((42 : ℤ) * v 7 + 0))))))))
    linarith only [cert]

private lemma m10_b4_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,15] : List ℕ), v i = 1) :
    (-12 : ℤ) ≤ (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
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
  by_contra! hfail
  have bad : (-18 : ℤ) * v 0 + (-12 : ℤ) * v 1 + (-12 : ℤ) * v 2 + (-6 : ℤ) * v 3 + (-12 : ℤ) * v 4 + (-6 : ℤ) * v 5 + (-6 : ℤ) * v 6 + (0 : ℤ) * v 7 + (-12 : ℤ) * v 8 + (-6 : ℤ) * v 9 + (-6 : ℤ) * v 10 + (0 : ℤ) * v 11 + (-6 : ℤ) * v 12 + (0 : ℤ) * v 13 + (0 : ℤ) * v 14 + (6 : ℤ) * v 15 ≤ (-13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 18 * (high 0) + 6 * hrow0 + 12 * hrow1 + 12 * hrow2 + 6 * hrow3 + 12 * hrow4 + 6 * hrow5 + 6 * hrow6 + 12 * hrow7 + 6 * hrow8 + 6 * hrow9 + 6 * hrow10
  omega

private lemma m10_b4_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-16 : ℤ) * v 0 + (-10 : ℤ) * v 1 + (-10 : ℤ) * v 2 + (-4 : ℤ) * v 3 + (-10 : ℤ) * v 4 + (-4 : ℤ) * v 5 + (-4 : ℤ) * v 6 + (2 : ℤ) * v 7 + (-10 : ℤ) * v 8 + (-4 : ℤ) * v 9 + (-4 : ℤ) * v 10 + (2 : ℤ) * v 11 + (-4 : ℤ) * v 12 + (2 : ℤ) * v 13 + (2 : ℤ) * v 14 + (8 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 2 * (low 7) + 2 * (low 11) + 2 * (low 13) + 2 * (low 14) + 8 * hrow0 + 16 * hrow1 + 10 * hrow2 + 10 * hrow3 + 4 * hrow4 + 10 * hrow5 + 4 * hrow6 + 4 * hrow7 + 10 * hrow8 + 4 * hrow9 + 4 * hrow10 + 4 * hrow11
  omega

private lemma m10_b4_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow6 : v 3 + v 9 - v 11 ≤ 1 := _join 3 9
  have hrow7 : v 10 + v 12 - v 14 ≤ 1 := _join 10 12
  have hrow8 : v 5 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 5)
  have hrow9 : v 6 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 6)
  by_contra! hfail
  have bad : (-14 : ℤ) * v 0 + (-8 : ℤ) * v 1 + (-8 : ℤ) * v 2 + (-2 : ℤ) * v 3 + (-8 : ℤ) * v 4 + (-2 : ℤ) * v 5 + (-2 : ℤ) * v 6 + (4 : ℤ) * v 7 + (-8 : ℤ) * v 8 + (-2 : ℤ) * v 9 + (-2 : ℤ) * v 10 + (4 : ℤ) * v 11 + (-2 : ℤ) * v 12 + (4 : ℤ) * v 13 + (4 : ℤ) * v 14 + (10 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 2 * (low 11) + 4 * (low 13) + 2 * (low 14) + 10 * hrow0 + 14 * hrow1 + 8 * hrow2 + 8 * hrow3 + 8 * hrow4 + 8 * hrow5 + 2 * hrow6 + 2 * hrow7 + 2 * hrow8 + 2 * hrow9
  omega

private lemma m10_b4_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow3 : v 3 + v 8 - v 11 ≤ 1 := _join 3 8
  have hrow4 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  by_contra! hfail
  have bad : (-12 : ℤ) * v 0 + (-6 : ℤ) * v 1 + (-6 : ℤ) * v 2 + (0 : ℤ) * v 3 + (-6 : ℤ) * v 4 + (0 : ℤ) * v 5 + (0 : ℤ) * v 6 + (6 : ℤ) * v 7 + (-6 : ℤ) * v 8 + (0 : ℤ) * v 9 + (0 : ℤ) * v 10 + (6 : ℤ) * v 11 + (0 : ℤ) * v 12 + (6 : ℤ) * v 13 + (6 : ℤ) * v 14 + (12 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 6 * (low 13) + 6 * (low 14) + 12 * hrow0 + 12 * hrow1 + 6 * hrow2 + 6 * hrow3 + 6 * hrow4
  omega

private lemma m10_b4_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow2 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow3 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow4 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow5 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-10 : ℤ) * v 0 + (-4 : ℤ) * v 1 + (-4 : ℤ) * v 2 + (2 : ℤ) * v 3 + (-4 : ℤ) * v 4 + (2 : ℤ) * v 5 + (2 : ℤ) * v 6 + (8 : ℤ) * v 7 + (-4 : ℤ) * v 8 + (2 : ℤ) * v 9 + (2 : ℤ) * v 10 + (8 : ℤ) * v 11 + (2 : ℤ) * v 12 + (8 : ℤ) * v 13 + (8 : ℤ) * v 14 + (14 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 2 * (high 0) + 2 * (low 5) + 2 * (low 10) + 8 * (low 11) + 8 * (low 13) + 8 * (low 14) + 14 * hrow0 + 2 * hrow1 + 2 * hrow2 + 2 * hrow3 + 2 * hrow4 + 8 * hrow5
  omega

private lemma m10_b4_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (10 : ℤ) * v 11 + (4 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (16 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow2 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow3 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow4 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow5 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  by_contra! hfail
  have bad : (-8 : ℤ) * v 0 + (-2 : ℤ) * v 1 + (-2 : ℤ) * v 2 + (4 : ℤ) * v 3 + (-2 : ℤ) * v 4 + (4 : ℤ) * v 5 + (4 : ℤ) * v 6 + (10 : ℤ) * v 7 + (-2 : ℤ) * v 8 + (4 : ℤ) * v 9 + (4 : ℤ) * v 10 + (10 : ℤ) * v 11 + (4 : ℤ) * v 12 + (10 : ℤ) * v 13 + (10 : ℤ) * v 14 + (16 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-14 : ℤ) := by
    linear_combination bad + 4 * (low 3) + 4 * (low 5) + 3 * (low 6) + 2 * (low 9) + 4 * (low 10) + 10 * (low 11) + 4 * (low 12) + 10 * (low 13) + 10 * (low 14) + 16 * hrow0 + 2 * hrow1 + hrow2 + 8 * hrow3 + hrow4 + hrow5
  omega

private lemma m10_b4_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (12 : ℤ) ≤ (-6 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (6 : ℤ) * v 3 + (0 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (12 : ℤ) * v 7 + (0 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (12 : ℤ) * v 11 + (6 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (18 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-6 : ℤ) * v 0 + (0 : ℤ) * v 1 + (0 : ℤ) * v 2 + (6 : ℤ) * v 3 + (0 : ℤ) * v 4 + (6 : ℤ) * v 5 + (6 : ℤ) * v 6 + (12 : ℤ) * v 7 + (0 : ℤ) * v 8 + (6 : ℤ) * v 9 + (6 : ℤ) * v 10 + (12 : ℤ) * v 11 + (6 : ℤ) * v 12 + (12 : ℤ) * v 13 + (12 : ℤ) * v 14 + (18 : ℤ) * v 15 ≤ (11 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 6 * (low 3) + 6 * (low 5) + 6 * (low 6) + 6 * (low 7) + 6 * (low 9) + 6 * (low 10) + 12 * (low 11) + 6 * (low 12) + 12 * (low 13) + 12 * (low 14) + 18 * hrow0 + 6 * hrow1
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m10_b4 (k : ℕ) (hk : k ≤ 6) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 4 ≤ k + U.card) :
    (if k = 0 then -12 else if k = 6 then 12 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 18) := by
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
      rcases h with hi | ⟨hk0, hi | hi7⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
      · exact hi7 ▸ h7D hk0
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
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 16).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 18) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m10_b4_layer_0 v bit join force7 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-12 : ℤ) ≤ ((-18 : ℤ) * v 0 + ((-12 : ℤ) * v 1 + ((-12 : ℤ) * v 2 + ((-6 : ℤ) * v 3 + ((-12 : ℤ) * v 4 + ((-6 : ℤ) * v 5 + ((-6 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-12 : ℤ) * v 8 + ((-6 : ℤ) * v 9 + ((-6 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-6 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((6 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 1 + (d i).card < 4 := by decide +kernel
    have cert := m10_b4_layer_1 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-16 : ℤ) * v 0 + ((-10 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-4 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-4 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-4 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 2 + (d i).card < 4 := by decide +kernel
    have cert := m10_b4_layer_2 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-14 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((4 : ℤ) * v 14 + ((10 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 3 + (d i).card < 4 := by decide +kernel
    have cert := m10_b4_layer_3 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-6 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((6 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((6 : ℤ) * v 13 + ((6 : ℤ) * v 14 + ((12 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m10_b4_layer_4 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-10 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((2 : ℤ) * v 5 + ((2 : ℤ) * v 6 + ((8 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((2 : ℤ) * v 9 + ((2 : ℤ) * v 10 + ((8 : ℤ) * v 11 + ((2 : ℤ) * v 12 + ((8 : ℤ) * v 13 + ((8 : ℤ) * v 14 + ((14 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m10_b4_layer_5 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-8 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((4 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((4 : ℤ) * v 5 + ((4 : ℤ) * v 6 + ((10 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((4 : ℤ) * v 9 + ((4 : ℤ) * v 10 + ((10 : ℤ) * v 11 + ((4 : ℤ) * v 12 + ((10 : ℤ) * v 13 + ((10 : ℤ) * v 14 + ((16 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m10_b4_layer_6 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (12 : ℤ) ≤ ((-6 : ℤ) * v 0 + ((0 : ℤ) * v 1 + ((0 : ℤ) * v 2 + ((6 : ℤ) * v 3 + ((0 : ℤ) * v 4 + ((6 : ℤ) * v 5 + ((6 : ℤ) * v 6 + ((12 : ℤ) * v 7 + ((0 : ℤ) * v 8 + ((6 : ℤ) * v 9 + ((6 : ℤ) * v 10 + ((12 : ℤ) * v 11 + ((6 : ℤ) * v 12 + ((12 : ℤ) * v 13 + ((12 : ℤ) * v 14 + ((18 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m11_b3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7] : List ℕ), v i = 1) :
    (-16 : ℤ) ≤ (-17 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-17 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 ≤ (-17 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 17 * (high 0) + hrow0 + 11 * hrow1 + 11 * hrow2 + 5 * hrow3 + 11 * hrow4 + 5 * hrow5 + 5 * hrow6
  omega

private lemma m11_b3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-6 : ℤ) := by
    linear_combination bad + 5 * hrow0 + 13 * hrow1 + 7 * hrow2 + 7 * hrow3 + hrow4 + 7 * hrow5 + hrow6 + hrow7
  omega

private lemma m11_b3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-8 : ℤ) := by
    linear_combination bad + (low 3) + (low 5) + (low 6) + 7 * hrow0 + 11 * hrow1 + 5 * hrow2 + 5 * hrow3 + 5 * hrow4
  omega

private lemma m11_b3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow3 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow4 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination 2 * bad + 3 * (low 3) + 3 * (low 5) + 3 * (low 6) + 18 * hrow0 + 18 * hrow1 + 3 * hrow2 + 3 * hrow3 + 3 * hrow4
  omega

private lemma m11_b3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow2 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow3 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination 2 * bad + 14 * (high 0) + 9 * (low 3) + 9 * (low 5) + 9 * (low 6) + 22 * hrow0 + hrow1 + hrow2 + hrow3
  omega

private lemma m11_b3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 5 * (high 0) + (low 1) + (low 2) + 7 * (low 3) + (low 4) + 7 * (low 5) + 7 * (low 6) + 13 * hrow0
  omega

private lemma m11_b3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-3 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (9 : ℤ) * v 3 + (3 : ℤ) * v 4 + (9 : ℤ) * v 5 + (9 : ℤ) * v 6 + (15 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-3 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (9 : ℤ) * v 3 + (3 : ℤ) * v 4 + (9 : ℤ) * v 5 + (9 : ℤ) * v 6 + (15 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination bad + 3 * (high 0) + 3 * (low 1) + 3 * (low 2) + 9 * (low 3) + 3 * (low 4) + 9 * (low 5) + 9 * (low 6) + 15 * hrow0
  omega

private lemma m11_b3_layer_8 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (16 : ℤ) ≤ (-1 : ℤ) * v 0 + (5 : ℤ) * v 1 + (5 : ℤ) * v 2 + (11 : ℤ) * v 3 + (5 : ℤ) * v 4 + (11 : ℤ) * v 5 + (11 : ℤ) * v 6 + (17 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-1 : ℤ) * v 0 + (5 : ℤ) * v 1 + (5 : ℤ) * v 2 + (11 : ℤ) * v 3 + (5 : ℤ) * v 4 + (11 : ℤ) * v 5 + (11 : ℤ) * v 6 + (17 : ℤ) * v 7 ≤ (15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + (high 0) + 5 * (low 1) + 5 * (low 2) + 11 * (low 3) + 5 * (low 4) + 11 * (low 5) + 11 * (low 6) + 17 * hrow0
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m11_b3 (k : ℕ) (hk : k ≤ 8) (D : Finset (Finset (Fin 3)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 5 ≤ k + U.card) :
    (if k = 0 then -16 else if k = 8 then 16 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 17) := by
  let d (i : ℕ) : Finset (Fin 3) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 3
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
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
  have all : ((List.range 8).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 8).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 8).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 17) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m11_b3_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-16 : ℤ) ≤ ((-17 : ℤ) * v 0 + ((-11 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((1 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · exfalso
    have hsz := outSize (by omega) univ full
    simp at hsz
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), 2 + (d i).card < 5 := by decide +kernel
    have cert := m11_b3_layer_2 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4] : List ℕ), 3 + (d i).card < 5 := by decide +kernel
    have cert := m11_b3_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((7 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 4 + (d i).card < 5 := by decide +kernel
    have cert := m11_b3_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((9 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_b3_layer_5 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((11 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_b3_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((1 : ℤ) * v 1 + ((1 : ℤ) * v 2 + ((7 : ℤ) * v 3 + ((1 : ℤ) * v 4 + ((7 : ℤ) * v 5 + ((7 : ℤ) * v 6 + ((13 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (7 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_b3_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-3 : ℤ) * v 0 + ((3 : ℤ) * v 1 + ((3 : ℤ) * v 2 + ((9 : ℤ) * v 3 + ((3 : ℤ) * v 4 + ((9 : ℤ) * v 5 + ((9 : ℤ) * v 6 + ((15 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (8 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_b3_layer_8 v bit join (fun i hi => stable i (hfx i hi))
    change (16 : ℤ) ≤ ((-1 : ℤ) * v 0 + ((5 : ℤ) * v 1 + ((5 : ℤ) * v 2 + ((11 : ℤ) * v 3 + ((5 : ℤ) * v 4 + ((11 : ℤ) * v 5 + ((11 : ℤ) * v 6 + ((17 : ℤ) * v 7 + 0))))))))
    linarith only [cert]

private lemma m11_b4_no3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15] : List ℕ), v i = 1) :
    (-14 : ℤ) ≤ (-15 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (1 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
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
  have bad : (-15 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (1 : ℤ) * v 15 ≤ (-15 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 15 * (high 0) + hrow0 + 11 * hrow1 + 11 * hrow2 + 7 * hrow3 + 11 * hrow4 + 7 * hrow5 + 7 * hrow6 + 3 * hrow7 + 11 * hrow8 + 7 * hrow9 + 7 * hrow10 + 3 * hrow11 + 7 * hrow12 + 3 * hrow13 + 3 * hrow14
  omega

private lemma m11_b4_no3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 7 ≤ 0 := (_small 7 (by decide +kernel)).le
  have hrow9 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow11 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow13 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow14 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow15 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-4 : ℤ) := by
    linear_combination bad + 3 * hrow0 + 13 * hrow1 + 9 * hrow2 + 9 * hrow3 + 5 * hrow4 + 9 * hrow5 + 5 * hrow6 + 5 * hrow7 + hrow8 + 9 * hrow9 + 5 * hrow10 + 5 * hrow11 + hrow12 + 5 * hrow13 + hrow14 + hrow15
  omega

private lemma m11_b4_no3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (5 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (5 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-6 : ℤ) := by
    linear_combination bad + (low 7) + (low 11) + (low 13) + (low 14) + 5 * hrow0 + 11 * hrow1 + 7 * hrow2 + 7 * hrow3 + 3 * hrow4 + 7 * hrow5 + 3 * hrow6 + 3 * hrow7 + 7 * hrow8 + 3 * hrow9 + 3 * hrow10 + 3 * hrow11
  omega

private lemma m11_b4_no3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow6 : v 3 + v 6 - v 7 ≤ 1 := _join 3 6
  have hrow7 : v 5 + v 9 - v 13 ≤ 1 := _join 5 9
  have hrow8 : v 10 + v 12 - v 14 ≤ 1 := _join 10 12
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 2 * (low 7) + 3 * (low 11) + 2 * (low 13) + 2 * (low 14) + 7 * hrow0 + 9 * hrow1 + 5 * hrow2 + 5 * hrow3 + 5 * hrow4 + 5 * hrow5 + hrow6 + hrow7 + hrow8
  omega

private lemma m11_b4_no3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-7 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (9 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow3 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow4 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow5 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow6 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow7 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (9 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-4 : ℤ) := by
    linear_combination bad + 5 * (low 7) + 5 * (low 11) + 5 * (low 13) + 5 * (low 14) + 9 * hrow0 + 7 * hrow1 + hrow2 + hrow3 + hrow4 + hrow5 + hrow6 + hrow7
  omega

private lemma m11_b4_no3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (11 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow2 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (11 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + 5 * (high 0) + 3 * (low 3) + 3 * (low 5) + 2 * (low 6) + 7 * (low 7) + 2 * (low 9) + 3 * (low 10) + 7 * (low 11) + 3 * (low 12) + 7 * (low 13) + 7 * (low 14) + 11 * hrow0 + hrow1 + hrow2
  omega

private lemma m11_b4_no3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-3 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (9 : ℤ) * v 7 + (1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (9 : ℤ) * v 11 + (5 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (13 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-3 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (9 : ℤ) * v 7 + (1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (9 : ℤ) * v 11 + (5 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (13 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + 3 * (high 0) + (low 1) + (low 2) + 5 * (low 3) + (low 4) + 5 * (low 5) + 5 * (low 6) + 9 * (low 7) + (low 8) + 5 * (low 9) + 5 * (low 10) + 9 * (low 11) + 5 * (low 12) + 9 * (low 13) + 9 * (low 14) + 13 * hrow0
  omega

private lemma m11_b4_no3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (14 : ℤ) ≤ (-1 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (7 : ℤ) * v 3 + (3 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (11 : ℤ) * v 7 + (3 : ℤ) * v 8 + (7 : ℤ) * v 9 + (7 : ℤ) * v 10 + (11 : ℤ) * v 11 + (7 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (15 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-1 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (7 : ℤ) * v 3 + (3 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (11 : ℤ) * v 7 + (3 : ℤ) * v 8 + (7 : ℤ) * v 9 + (7 : ℤ) * v 10 + (11 : ℤ) * v 11 + (7 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (15 : ℤ) * v 15 ≤ (13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + (high 0) + 3 * (low 1) + 3 * (low 2) + 7 * (low 3) + 3 * (low 4) + 7 * (low 5) + 7 * (low 6) + 11 * (low 7) + 3 * (low 8) + 7 * (low 9) + 7 * (low 10) + 11 * (low 11) + 7 * (low 12) + 11 * (low 13) + 11 * (low 14) + 15 * hrow0
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m11_b4_no3 (k : ℕ) (hk : k ≤ 7) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 4 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 5 ≤ k + U.card) :
    (if k = 0 then -14 else if k = 7 then 14 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 15) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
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
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 16).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 15) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 0 < (d i).card ∧ (d i).card < 4 := by decide +kernel
    have cert := m11_b4_no3_layer_0 v bit join (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-14 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-11 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-7 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-7 : ℤ) * v 5 + ((-7 : ℤ) * v 6 + ((-3 : ℤ) * v 7 + ((-11 : ℤ) * v 8 + ((-7 : ℤ) * v 9 + ((-7 : ℤ) * v 10 + ((-3 : ℤ) * v 11 + ((-7 : ℤ) * v 12 + ((-3 : ℤ) * v 13 + ((-3 : ℤ) * v 14 + ((1 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 1 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_no3_layer_1 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((-1 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((-1 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((-1 : ℤ) * v 13 + ((-1 : ℤ) * v 14 + ((3 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 2 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_no3_layer_2 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((5 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 3 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_no3_layer_3 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((7 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 4 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_no3_layer_4 v bit join (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((9 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_b4_no3_layer_5 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-1 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((3 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((3 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((7 : ℤ) * v 14 + ((11 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_b4_no3_layer_6 v bit join (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-3 : ℤ) * v 0 + ((1 : ℤ) * v 1 + ((1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((9 : ℤ) * v 7 + ((1 : ℤ) * v 8 + ((5 : ℤ) * v 9 + ((5 : ℤ) * v 10 + ((9 : ℤ) * v 11 + ((5 : ℤ) * v 12 + ((9 : ℤ) * v 13 + ((9 : ℤ) * v 14 + ((13 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (7 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m11_b4_no3_layer_7 v bit join (fun i hi => stable i (hfx i hi))
    change (14 : ℤ) ≤ ((-1 : ℤ) * v 0 + ((3 : ℤ) * v 1 + ((3 : ℤ) * v 2 + ((7 : ℤ) * v 3 + ((3 : ℤ) * v 4 + ((7 : ℤ) * v 5 + ((7 : ℤ) * v 6 + ((11 : ℤ) * v 7 + ((3 : ℤ) * v 8 + ((7 : ℤ) * v 9 + ((7 : ℤ) * v 10 + ((11 : ℤ) * v 11 + ((7 : ℤ) * v 12 + ((11 : ℤ) * v 13 + ((11 : ℤ) * v 14 + ((15 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m11_b4_has3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,15] : List ℕ), v i = 1) :
    (-18 : ℤ) ≤ (-19 : ℤ) * v 0 + (-13 : ℤ) * v 1 + (-13 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (5 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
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
  by_contra! hfail
  have bad : (-19 : ℤ) * v 0 + (-13 : ℤ) * v 1 + (-13 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (5 : ℤ) * v 15 ≤ (-19 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 19 * (high 0) + (high 7) + (high 11) + (high 13) + (high 14) + 5 * hrow0 + 13 * hrow1 + 13 * hrow2 + 7 * hrow3 + 13 * hrow4 + 7 * hrow5 + 7 * hrow6 + 13 * hrow7 + 7 * hrow8 + 7 * hrow9 + 7 * hrow10
  omega

private lemma m11_b4_has3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-17 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (7 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-17 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (7 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-8 : ℤ) := by
    linear_combination bad + (low 7) + (low 11) + (low 13) + (low 14) + 7 * hrow0 + 17 * hrow1 + 11 * hrow2 + 11 * hrow3 + 5 * hrow4 + 11 * hrow5 + 5 * hrow6 + 5 * hrow7 + 11 * hrow8 + 5 * hrow9 + 5 * hrow10 + 5 * hrow11
  omega

private lemma m11_b4_has3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow5 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow6 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow7 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow9 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow10 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 3 * (low 7) + 3 * (low 11) + 3 * (low 13) + 3 * (low 14) + 9 * hrow0 + 15 * hrow1 + 9 * hrow2 + 9 * hrow3 + 3 * hrow4 + 9 * hrow5 + 3 * hrow6 + 3 * hrow7 + 9 * hrow8 + 3 * hrow9 + 3 * hrow10 + 3 * hrow11
  omega

private lemma m11_b4_has3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow3 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow6 : v 9 + v 10 - v 11 ≤ 1 := _join 9 10
  have hrow7 : v 9 + v 12 - v 13 ≤ 1 := _join 9 12
  have hrow8 : v 10 + v 12 - v 14 ≤ 1 := _join 10 12
  have hrow9 : v 3 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 3)
  have hrow10 : v 5 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 5)
  have hrow11 : v 6 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 6)
  by_contra! hfail
  have bad : (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-21 : ℤ) := by
    linear_combination 2 * bad + 4 * (low 7) + 9 * (low 11) + 9 * (low 13) + 9 * (low 14) + 22 * hrow0 + 26 * hrow1 + 14 * hrow2 + 14 * hrow3 + 14 * hrow4 + 14 * hrow5 + hrow6 + hrow7 + hrow8 + 2 * hrow9 + 2 * hrow10 + 2 * hrow11
  omega

private lemma m11_b4_has3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (13 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow2 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow3 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow4 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow5 : v 3 + v 8 - v 11 ≤ 1 := _join 3 8
  have hrow6 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow7 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 1)
  have hrow8 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow9 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (13 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-13 : ℤ) := by
    linear_combination 2 * bad + (low 3) + 2 * (low 5) + 2 * (low 6) + 10 * (low 11) + 14 * (low 13) + 14 * (low 14) + 26 * hrow0 + 22 * hrow1 + 5 * hrow2 + 2 * hrow3 + 2 * hrow4 + 4 * hrow5 + 2 * hrow6 + 3 * hrow7 + 3 * hrow8 + 8 * hrow9
  omega

private lemma m11_b4_has3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (9 : ℤ) * v 11 + (3 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (15 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow2 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow3 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (9 : ℤ) * v 11 + (3 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (15 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + 3 * (low 3) + 3 * (low 5) + 3 * (low 10) + 9 * (low 11) + 3 * (low 12) + 9 * (low 13) + 9 * (low 14) + 15 * hrow0 + 3 * hrow1 + 3 * hrow2 + 9 * hrow3
  omega

private lemma m11_b4_has3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (11 : ℤ) * v 11 + (5 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (17 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow2 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  have hrow3 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 2)
  have hrow4 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 4)
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (11 : ℤ) * v 11 + (5 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (17 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-17 : ℤ) := by
    linear_combination bad + 5 * (low 3) + 5 * (low 5) + 5 * (low 6) + 2 * (low 7) + 4 * (low 9) + 5 * (low 10) + 11 * (low 11) + 5 * (low 12) + 11 * (low 13) + 11 * (low 14) + 17 * hrow0 + hrow1 + 7 * hrow2 + hrow3 + hrow4
  omega

private lemma m11_b4_has3_layer_7 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force7 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (18 : ℤ) ≤ (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 + (1 : ℤ) * v 8 + (7 : ℤ) * v 9 + (7 : ℤ) * v 10 + (13 : ℤ) * v 11 + (7 : ℤ) * v 12 + (13 : ℤ) * v 13 + (13 : ℤ) * v 14 + (19 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow1 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_force7 0)
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 + (1 : ℤ) * v 8 + (7 : ℤ) * v 9 + (7 : ℤ) * v 10 + (13 : ℤ) * v 11 + (7 : ℤ) * v 12 + (13 : ℤ) * v 13 + (13 : ℤ) * v 14 + (19 : ℤ) * v 15 ≤ (17 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-2 : ℤ) := by
    linear_combination bad + (low 1) + (low 2) + 7 * (low 3) + (low 4) + 7 * (low 5) + 7 * (low 6) + 8 * (low 7) + (low 8) + 7 * (low 9) + 7 * (low 10) + 13 * (low 11) + 7 * (low 12) + 13 * (low 13) + 13 * (low 14) + 19 * hrow0 + 5 * hrow1
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m11_b4_has3 (k : ℕ) (hk : k ≤ 7) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) ∈ D)
    (minSize0 : k = 0 → ∀ U ∈ D, U.card = 0 ∨ 3 ≤ U.card)
    (outSize : 0 < k → ∀ U ∈ D, 5 ≤ k + U.card) :
    (if k = 0 then -18 else if k = 7 then 18 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 19) := by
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
      rcases h with hi | ⟨hk0, hi | hi7⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
      · exact hi7 ▸ h7D hk0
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
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 16).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 19) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), 0 < (d i).card ∧ (d i).card < 3 := by decide +kernel
    have cert := m11_b4_has3_layer_0 v bit join force7 (fun i hi => exclude0 rfl i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-18 : ℤ) ≤ ((-19 : ℤ) * v 0 + ((-13 : ℤ) * v 1 + ((-13 : ℤ) * v 2 + ((-7 : ℤ) * v 3 + ((-13 : ℤ) * v 4 + ((-7 : ℤ) * v 5 + ((-7 : ℤ) * v 6 + ((-1 : ℤ) * v 7 + ((-13 : ℤ) * v 8 + ((-7 : ℤ) * v 9 + ((-7 : ℤ) * v 10 + ((-1 : ℤ) * v 11 + ((-7 : ℤ) * v 12 + ((-1 : ℤ) * v 13 + ((-1 : ℤ) * v 14 + ((5 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 1 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_has3_layer_1 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-17 : ℤ) * v 0 + ((-11 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-11 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((7 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 2 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_has3_layer_2 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((9 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 3 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_has3_layer_3 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((11 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 4 + (d i).card < 5 := by decide +kernel
    have cert := m11_b4_has3_layer_4 v bit join force7 (fun i hi => excludePos (by omega) i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((7 : ℤ) * v 14 + ((13 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m11_b4_has3_layer_5 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((9 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((3 : ℤ) * v 10 + ((9 : ℤ) * v 11 + ((3 : ℤ) * v 12 + ((9 : ℤ) * v 13 + ((9 : ℤ) * v 14 + ((15 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (6 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m11_b4_has3_layer_6 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((11 : ℤ) * v 7 + ((-1 : ℤ) * v 8 + ((5 : ℤ) * v 9 + ((5 : ℤ) * v 10 + ((11 : ℤ) * v 11 + ((5 : ℤ) * v 12 + ((11 : ℤ) * v 13 + ((11 : ℤ) * v 14 + ((17 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (7 = 0 ∧ (d i = ∅ ∨ i = 7)) := by decide +kernel
    have cert := m11_b4_has3_layer_7 v bit join force7 (fun i hi => stable i (hfx i hi))
    change (18 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((1 : ℤ) * v 1 + ((1 : ℤ) * v 2 + ((7 : ℤ) * v 3 + ((1 : ℤ) * v 4 + ((7 : ℤ) * v 5 + ((7 : ℤ) * v 6 + ((13 : ℤ) * v 7 + ((1 : ℤ) * v 8 + ((7 : ℤ) * v 9 + ((7 : ℤ) * v 10 + ((13 : ℤ) * v 11 + ((7 : ℤ) * v 12 + ((13 : ℤ) * v 13 + ((13 : ℤ) * v 14 + ((19 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma run_support_case {m b min0 outMin : ℕ} (F : Finset (Finset (Fin m)))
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
    slice_support F e K huc hempty huniv hmin0 hout sub
  let D := (univ : Finset (Finset (Fin b))).filter fun U => K ∪ U.map e ∈ F
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      ((2 * wi : ℕ) * ((X ∩ B).card : ℤ) + (2 * wo : ℕ) * ((X \ B).card : ℤ) - (W : ℤ))) =
      ∑ U ∈ D, ((2 * wi : ℕ) * (U.card : ℤ) + (2 * wo : ℕ) * (K.card : ℤ) - (W : ℤ)) := by
    calc
      _ = ∑ X ∈ F.filter (fun X => X \ B = K),
          ((2 * wi : ℕ) * ((X ∩ B).card : ℤ) + (2 * wo : ℕ) * (K.card : ℤ) - (W : ℤ)) := by
        apply sum_congr rfl
        intro X hx
        rw [(mem_filter.mp hx).2]
      _ = _ := sums (fun j => (2 * wi : ℕ) * (j : ℤ) + (2 * wo : ℕ) * (K.card : ℤ) - (W : ℤ))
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

private lemma prove_m10 (F : Finset (Finset (Fin 10)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h3ex : ∃ S ∈ F, S.card = 3)
    (hsup : ((F.filter (fun A => A.card = 3)).biUnion id).card ≤ 4) :
    ∃ i : Fin 10, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨S, hSF, hS3⟩ := h3ex
  let G := F.filter (fun A => A.card = 3)
  let B := G.biUnion id
  have hSG : S ∈ G := mem_filter.mpr ⟨hSF, hS3⟩
  have hSB : S ⊆ B := fun x hx => mem_biUnion.mpr ⟨S, hSG, hx⟩
  have hBF : B ∈ F := biUnion_mem huc (filter_subset _ _) ⟨S, hSG⟩
  have hBge3 : 3 ≤ B.card := hS3 ▸ card_le_card hSB
  have hout : ∀ X ∈ F, ¬ X ⊆ B → 4 ≤ X.card := by
    intro X hXF hnot
    have hXne : X.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      exact hnot (hno ▸ empty_subset B)
    have h3 := hmin3 X hXF hXne
    have hne3 : X.card ≠ 3 := by
      intro hc3
      exact hnot (fun x hx => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hXF, hc3⟩, hx⟩)
    omega
  change B.card ≤ 4 at hsup
  rcases (show B.card = 3 ∨ B.card = 4 by omega) with hB3 | hB4
  · obtain ⟨e, heB⟩ := coordinates B hB3
    exact run_support_case (min0 := 3) (outMin := 4) F e 7 3 42 42 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD _ sm0 smP => by simpa using fiber_m10_b3 k hk D uc topD zD sm0 smP)
  · obtain ⟨e, heB, heS⟩ := sub3_in_4_coords S B hSB hS3 hB4
    exact run_support_case (min0 := 3) (outMin := 4) F e 3 1 18 12 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD fix sm0 smP => by
        simpa using fiber_m10_b4 k hk D uc topD zD (fix _ (heS.symm ▸ hSF)) sm0 smP)

private lemma prove_m11 (F : Finset (Finset (Fin 11)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F)
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h34ex : ∃ S ∈ F, S.card = 3 ∨ S.card = 4)
    (hsup : ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card ≤ 4) :
    ∃ i : Fin 11, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨S, hSF, hS34⟩ := h34ex
  let G := F.filter (fun A => A.card = 3 ∨ A.card = 4)
  let B := G.biUnion id
  have hSG : S ∈ G := mem_filter.mpr ⟨hSF, hS34⟩
  have hSB : S ⊆ B := fun x hx => mem_biUnion.mpr ⟨S, hSG, hx⟩
  have hBF : B ∈ F := biUnion_mem huc (filter_subset _ _) ⟨S, hSG⟩
  have hBge3 : 3 ≤ B.card := by
    have hSc : 3 ≤ S.card := by rcases hS34 with h | h <;> omega
    exact hSc.trans (card_le_card hSB)
  have hout : ∀ X ∈ F, ¬ X ⊆ B → 5 ≤ X.card := by
    intro X hXF hnot
    have hXne : X.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      exact hnot (hno ▸ empty_subset B)
    have h3 := hmin3 X hXF hXne
    have hne34 : ¬ (X.card = 3 ∨ X.card = 4) := by
      intro hc34
      exact hnot (fun x hx => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hXF, hc34⟩, hx⟩)
    omega
  change B.card ≤ 4 at hsup
  rcases (show B.card = 3 ∨ B.card = 4 by omega) with hB3 | hB4
  · obtain ⟨e, heB⟩ := coordinates B hB3
    exact run_support_case (min0 := 3) (outMin := 5) F e 3 1 17 16 hempty huniv huc
      (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
      (fun k hk D uc topD zD _ sm0 smP => by simpa using fiber_m11_b3 k hk D uc topD zD sm0 smP)
  · by_cases h3 : ∃ T ∈ F, T.card = 3
    · obtain ⟨T, hTF, hT3⟩ := h3
      have hTB : T ⊆ B := fun x hx =>
        mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hTF, Or.inl hT3⟩, hx⟩
      obtain ⟨e, heB, heT⟩ := sub3_in_4_coords T B hTB hT3 hB4
      exact run_support_case (min0 := 3) (outMin := 5) F e 3 1 19 18 hempty huniv huc
        (heB.symm ▸ hBF) hmin3 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD fix sm0 smP => by
          simpa using fiber_m11_b4_has3 k hk D uc topD zD (fix _ (heT.symm ▸ hTF)) sm0 smP)
    · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
        intro A hAF hAne
        have h3le := hmin3 A hAF hAne
        have hne3 : A.card ≠ 3 := fun hc => h3 ⟨A, hAF, hc⟩
        omega
      obtain ⟨e, heB⟩ := coordinates B hB4
      exact run_support_case (min0 := 4) (outMin := 5) F e 2 1 15 14 hempty huniv huc
        (heB.symm ▸ hBF) hmin4 (by simpa [heB] using hout) (by omega) (by omega) (by omega)
        (fun k hk D uc topD zD _ sm0 smP => by
          simpa using fiber_m11_b4_no3 k hk D uc topD zD sm0 smP)

lemma prove_h2 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro m
  by_cases hm10 : m = 10
  · subst hm10
    intro F hempty huniv huc hmin3 hcases
    rcases hcases with ⟨_, h3ex, hsup⟩ | ⟨hbad, _, _⟩
    · exact prove_m10 F hempty huniv huc hmin3 h3ex hsup
    · omega
  by_cases hm11 : m = 11
  · subst hm11
    intro F hempty huniv huc hmin3 hcases
    rcases hcases with ⟨hbad, _, _⟩ | ⟨_, h34ex, hsup⟩
    · omega
    · exact prove_m11 F hempty huniv huc hmin3 h34ex hsup
  intro F _ _ _ _ hcases
  rcases hcases with ⟨heq10, _, _⟩ | ⟨heq11, _, _⟩
  · exact (hm10 heq10).elim
  · exact (hm11 heq11).elim

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2.prove_h2
