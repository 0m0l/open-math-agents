import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

-- Bitmask infrastructure on Fin 13
private def maskOf (S : Block13) : ℕ :=
  (List.finRange 13).foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) 0

private lemma testBit_one_shl (n k : ℕ) : (1 <<< n).testBit k = decide (n = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma maskOf_testBit_aux : ∀ (l : List (Fin 13)) (S : Block13) (k : ℕ),
    (l.foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) 0).testBit k =
      decide (∃ x ∈ l, x ∈ S ∧ x.1 = k) := by
  have hgen : ∀ (l : List (Fin 13)) (S : Block13) (init : ℕ) (k : ℕ),
      (l.foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) init).testBit k =
        (init.testBit k || decide (∃ x ∈ l, x ∈ S ∧ x.1 = k)) := by
    intro l S init k
    induction l generalizing init with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, ih]
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceIte, Nat.testBit_or, testBit_one_shl]
        cases h1 : init.testBit k <;> by_cases h2 : a.1 = k <;> by_cases h3 : ∃ x ∈ t, x ∈ S ∧ x.1 = k <;>
          simp_all [List.mem_cons]
      · simp only [ha, ↓reduceIte]
        cases h1 : init.testBit k <;> by_cases h3 : ∃ x ∈ t, x ∈ S ∧ x.1 = k <;>
          simp_all [List.mem_cons]
  intro l S k
  rw [hgen l S 0 k, Nat.zero_testBit, Bool.false_or]

private lemma maskOf_testBit (S : Block13) (k : ℕ) :
    (maskOf S).testBit k = decide (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ S) := by
  unfold maskOf
  rw [maskOf_testBit_aux]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x, _, hxS, rfl⟩; exact ⟨x.2, hxS⟩
  · rintro ⟨hk, hxS⟩; exact ⟨⟨k, hk⟩, List.mem_finRange _, hxS, rfl⟩

private lemma maskOf_inj : Function.Injective maskOf := by
  intro A B h
  ext x
  have ht := congrArg (fun m => m.testBit x.1) h
  rw [maskOf_testBit, maskOf_testBit] at ht
  have hiff := decide_eq_decide.mp ht
  constructor
  · intro hx; exact (hiff.mp ⟨x.2, hx⟩).2
  · intro hx; exact (hiff.mpr ⟨x.2, hx⟩).2

private def bDisj (m1 m2 : ℕ) : Bool := (m1 &&& m2) == 0

private def bHit1 (m1 m2 : ℕ) : Bool :=
  let x := m1 &&& m2
  x != 0 && (x &&& (x - 1)) == 0

private def bLin (m1 m2 : ℕ) : Bool :=
  let x := m1 &&& m2
  (x &&& (x - 1)) == 0

private lemma maskOf_bDisj {A B : Block13} (h : Disjoint A B) : bDisj (maskOf A) (maskOf B) = true := by
  unfold bDisj; rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.zero_testBit, maskOf_testBit, maskOf_testBit]
  by_cases h1 : ∃ hk : k < 13, (⟨k, hk⟩ : Fin 13) ∈ A
  · obtain ⟨hk, hA⟩ := h1
    have hB : ¬ (⟨k, hk⟩ : Fin 13) ∈ B := fun hb => disjoint_left.mp h hA hb
    have h2 : ¬ ∃ hk : k < 13, (⟨k, hk⟩ : Fin 13) ∈ B := fun ⟨_, hb⟩ => hB hb
    simp [h2]
  · simp [h1]

private lemma maskOf_bHit1 {A B : Block13} (h : (A ∩ B).card = 1) : bHit1 (maskOf A) (maskOf B) = true := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h
  have hAB : maskOf A &&& maskOf B = 1 <<< x.1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit, testBit_one_shl]
    by_cases hk : x.1 = k
    · subst hk
      have hxm : x ∈ A ∩ B := hx ▸ mem_singleton_self x
      simp [(mem_inter.mp hxm).1, (mem_inter.mp hxm).2]
    · simp only [hk, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra hboth; push Not at hboth
      obtain ⟨⟨hk13, hA⟩, ⟨_, hB⟩⟩ := hboth
      have hm : (⟨k, hk13⟩ : Fin 13) ∈ A ∩ B := mem_inter.mpr ⟨hA, hB⟩
      rw [hx, mem_singleton] at hm
      exact hk (congrArg Fin.val hm.symm)
  unfold bHit1; rw [hAB]
  have hne : (1 <<< x.1) != 0 := by fin_cases x <;> decide
  have hand : ((1 <<< x.1) &&& ((1 <<< x.1) - 1)) == 0 := by fin_cases x <;> decide
  simp [hne, hand]

private lemma maskOf_bLin {A B : Block13} (h : (A ∩ B).card ≤ 1) : bLin (maskOf A) (maskOf B) = true := by
  rcases (by omega : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1) with h0 | h1
  · have hd : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    have h0' := maskOf_bDisj hd
    unfold bDisj at h0'; rw [beq_iff_eq] at h0'
    unfold bLin; rw [h0']; decide
  · have h1' := maskOf_bHit1 h1
    unfold bHit1 at h1'; simp only [Bool.and_eq_true] at h1'
    exact h1'.2

private lemma bDisj_of_maskOf {A B : Block13} (h : bDisj (maskOf A) (maskOf B) = true) : Disjoint A B := by
  unfold bDisj at h; rw [beq_iff_eq] at h
  rw [disjoint_left]; intro x hxA hxB
  have ht := congrArg (fun m => m.testBit x.1) h
  rw [Nat.testBit_and, Nat.zero_testBit, maskOf_testBit, maskOf_testBit] at ht
  have h1 : decide (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ A) = true := decide_eq_true ⟨x.2, hxA⟩
  have h2 : decide (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ B) = true := decide_eq_true ⟨x.2, hxB⟩
  rw [h1, h2] at ht; exact Bool.noConfusion ht

private def mk3 (a b c : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
private def mk4 (a b c d : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)

private lemma maskOf_mk3 (a b c : Fin 13) :
    maskOf ({a, b, c} : Block13) = mk3 a.1 b.1 c.1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit]; unfold mk3
  rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases hk : k < 13
  · simp only [hk, exists_true_left, mem_insert, mem_singleton]
    by_cases h1 : a.1 = k <;> by_cases h2 : b.1 = k <;> by_cases h3 : c.1 = k <;>
      simp [h1, h2, h3, Fin.ext_iff, eq_comm]
  · have ha : a.1 ≠ k := fun h => hk (h ▸ a.2)
    have hb : b.1 ≠ k := fun h => hk (h ▸ b.2)
    have hc : c.1 ≠ k := fun h => hk (h ▸ c.2)
    simp [hk, ha, hb, hc]

private lemma maskOf_mk4 (a b c d : Fin 13) :
    maskOf ({a, b, c, d} : Block13) = mk4 a.1 b.1 c.1 d.1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit]; unfold mk4
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    testBit_one_shl, testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases hk : k < 13
  · simp only [hk, exists_true_left, mem_insert, mem_singleton]
    by_cases h1 : a.1 = k <;> by_cases h2 : b.1 = k <;> by_cases h3 : c.1 = k <;> by_cases h4 : d.1 = k <;>
      simp [h1, h2, h3, h4, Fin.ext_iff, eq_comm]
  · have ha : a.1 ≠ k := fun h => hk (h ▸ a.2)
    have hb : b.1 ≠ k := fun h => hk (h ▸ b.2)
    have hc : c.1 ≠ k := fun h => hk (h ▸ c.2)
    have hd : d.1 ≠ k := fun h => hk (h ▸ d.2)
    simp [hk, ha, hb, hc, hd]

-- Complete lists of all 3-blocks and filtered 4-blocks on Fin 13
private def allBlocks3 : List ℕ :=
  (List.range 13).flatMap fun a =>
    ((List.range 13).filter fun b => a < b).flatMap fun b =>
      ((List.range 13).filter fun c => b < c).map fun c => mk3 a b c

private lemma mem_allBlocks3_of_card3 (B : Block13) (h3 : B.card = 3) : maskOf B ∈ allBlocks3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
  have hsort : ∀ (u v w : Fin 13), u ≠ v → u ≠ w → v ≠ w →
      ∃ a b c : Fin 13, a.1 < b.1 ∧ b.1 < c.1 ∧ ({u, v, w} : Block13) = {a, b, c} := by
    intro u v w huv huw hvw
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h1 | h1
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw) with h2 | h2
      · exact ⟨u, v, w, h1, h2, rfl⟩
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw) with h3 | h3
        · exact ⟨u, w, v, h3, h2, by ext q; simp; tauto⟩
        · exact ⟨w, u, v, h3, h1, by ext q; simp; tauto⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw) with h2 | h2
      · exact ⟨v, u, w, h1, h2, by ext q; simp; tauto⟩
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw) with h3 | h3
        · exact ⟨v, w, u, h3, h2, by ext q; simp; tauto⟩
        · exact ⟨w, v, u, h3, h1, by ext q; simp; tauto⟩
  obtain ⟨a, b, c, hab, hbc, heq⟩ := hsort x y z hxy hxz hyz
  rw [heq, maskOf_mk3]
  unfold allBlocks3
  refine List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr a.2, List.mem_flatMap.mpr ⟨b.1, ?_, List.mem_map.mpr ⟨c.1, ?_, rfl⟩⟩⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr b.2, decide_eq_true hab⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr c.2, decide_eq_true hbc⟩

private def cands4Hit (baseMasks : List ℕ) : List ℕ :=
  (List.range 13).flatMap fun a =>
    ((List.range 13).filter fun b => a < b).flatMap fun b =>
      ((List.range 13).filter fun c => b < c).flatMap fun c =>
        (((List.range 13).filter fun d => c < d).map fun d => mk4 a b c d).filter fun m =>
          baseMasks.all fun bm => bHit1 m bm

private lemma pairwise_lt_sort {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

private lemma mem_cands4Hit_of_card4 (baseMasks : List ℕ) (B : Block13) (h4 : B.card = 4)
    (hhit : ∀ bm ∈ baseMasks, bHit1 (maskOf B) bm = true) : maskOf B ∈ cands4Hit baseMasks := by
  have hlen : (B.sort (· ≤ ·)).length = 4 := by rw [length_sort, h4]
  have hnd : (B.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort B
  match hs : B.sort (· ≤ ·) with
  | [a, b, c, d] =>
    rw [hs] at hnd
    have hab : a.1 < b.1 := List.pairwise_cons.mp hnd |>.1 b (by simp)
    have hbc : b.1 < c.1 := List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2 |>.1 c (by simp)
    have hcd : c.1 < d.1 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2).2 |>.1 d (by simp)
    have hBeq : B = {a, b, c, d} := by
      ext q; rw [← mem_sort (r := (· ≤ ·)), hs]; simp
    rw [hBeq, maskOf_mk4] at hhit ⊢
    unfold cands4Hit
    refine List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr a.2,
      List.mem_flatMap.mpr ⟨b.1, List.mem_filter.mpr ⟨List.mem_range.mpr b.2, decide_eq_true hab⟩,
        List.mem_flatMap.mpr ⟨c.1, List.mem_filter.mpr ⟨List.mem_range.mpr c.2, decide_eq_true hbc⟩,
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d.1, List.mem_filter.mpr ⟨List.mem_range.mpr d.2, decide_eq_true hcd⟩, rfl⟩,
            List.all_eq_true.mpr hhit⟩⟩⟩⟩
  | [] => rw [hs] at hlen; simp at hlen
  | [_] => rw [hs] at hlen; simp at hlen
  | [_, _] => rw [hs] at hlen; simp at hlen
  | [_, _, _] => rw [hs] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen

private def candsC5 (baseMasks : List ℕ) : List (ℕ × Bool) :=
  ((allBlocks3.filter fun m => baseMasks.all fun bm => bHit1 m bm).map fun m => (m, false)) ++
  ((cands4Hit baseMasks).map fun m => (m, true))

private lemma mem_candsC5 (baseMasks : List ℕ) (B : Block13) (h34 : B.card = 3 ∨ B.card = 4)
    (hhit : ∀ bm ∈ baseMasks, bHit1 (maskOf B) bm = true) :
    (maskOf B, decide (B.card = 4)) ∈ candsC5 baseMasks := by
  unfold candsC5
  rcases h34 with h3 | h4
  · rw [h3]; simp only [Nat.reduceEqDiff, decide_false]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨maskOf B,
      List.mem_filter.mpr ⟨mem_allBlocks3_of_card3 B h3, List.all_eq_true.mpr hhit⟩, rfl⟩)
  · rw [h4]; simp only [decide_true]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨maskOf B, mem_cands4Hit_of_card4 baseMasks B h4 hhit, rfl⟩)

-- Canonical C_5 bases for C4 ∈ {∅, {0}, {0,1}, {0,2}}
private def baseC5_0 : List ℕ := [mk3 0 3 5, mk3 1 4 6, mk3 0 2 7, mk3 1 3 8, mk3 2 4 9]
private def baseC5_1 : List ℕ := [mk4 0 3 5 10, mk3 1 4 6, mk3 0 2 7, mk3 1 3 8, mk3 2 4 9]
private def baseC5_2 : List ℕ := [mk4 0 3 5 10, mk4 1 4 6 11, mk3 0 2 7, mk3 1 3 8, mk3 2 4 9]
private def baseC5_3 : List ℕ := [mk4 0 3 5 10, mk3 1 4 6, mk4 0 2 7 11, mk3 1 3 8, mk3 2 4 9]

private def solA : List ℕ := [mk3 1 2 5, mk4 1 7 9 10, mk4 2 6 8 10, mk4 4 5 7 8]
private def solB : List ℕ := [mk3 1 2 10, mk4 1 5 7 9, mk4 2 5 6 8, mk4 4 7 8 10]

private def checkK4CliquesAux (cands : List (ℕ × Bool)) (maxK4 : ℕ) (allowSol : Bool) : Bool :=
  let rec go4 (p0 p1 p2 : ℕ × Bool) (n4 : ℕ) : List (ℕ × Bool) → Bool
    | [] => true
    | p3 :: rest =>
      let ok3 :=
        let tot := n4 + if p3.2 then 1 else 0
        if tot > maxK4 then true
        else if !(bHit1 p0.1 p3.1 && bHit1 p1.1 p3.1 && bHit1 p2.1 p3.1) then true
        else if !allowSol then false
        else
          let s := [p0.1, p1.1, p2.1, p3.1]
          (s.all fun m => solA.contains m) || (s.all fun m => solB.contains m)
      ok3 && go4 p0 p1 p2 n4 rest
  let rec go3 (p0 p1 : ℕ × Bool) (n4 : ℕ) : List (ℕ × Bool) → Bool
    | [] => true
    | p2 :: rest =>
      let tot := n4 + if p2.2 then 1 else 0
      let ok2 :=
        if tot > maxK4 || !(bHit1 p0.1 p2.1 && bHit1 p1.1 p2.1) then true
        else go4 p0 p1 p2 tot rest
      ok2 && go3 p0 p1 n4 rest
  let rec go2 (p0 : ℕ × Bool) (n4 : ℕ) : List (ℕ × Bool) → Bool
    | [] => true
    | p1 :: rest =>
      let tot := n4 + if p1.2 then 1 else 0
      let ok1 :=
        if tot > maxK4 || !bHit1 p0.1 p1.1 then true
        else go3 p0 p1 tot rest
      ok1 && go2 p0 n4 rest
  let rec go1 : List (ℕ × Bool) → Bool
    | [] => true
    | p0 :: rest =>
      let n4 := if p0.2 then 1 else 0
      let ok0 := if n4 > maxK4 then true else go2 p0 n4 rest
      ok0 && go1 rest
  go1 cands

private def candsC5_0Lit : List (ℕ × Bool) := [(515, false), (273, false), (38, false), (76, false), (152, false), (1539, true), (2563, true), (4611, true), (1297, true), (2321, true), (4369, true), (833, true), (1062, true), (2086, true), (4134, true), (674, true), (1100, true), (2124, true), (4172, true), (356, true), (1176, true), (2200, true), (4248, true), (712, true), (432, true)]
private def candsC5_1Lit : List (ℕ × Bool) := [(515, false), (273, false), (38, false), (1030, false), (76, false), (152, false), (2563, true), (4611, true), (2321, true), (4369, true), (833, true), (2086, true), (4134, true), (3078, true), (5126, true), (674, true), (1666, true), (2124, true), (4172, true), (356, true), (1348, true), (2200, true), (4248, true), (712, true), (432, true), (1424, true)]
private def candsC5_2Lit : List (ℕ × Bool) := [(515, false), (273, false), (38, false), (1030, false), (76, false), (2060, false), (152, false), (4611, true), (4369, true), (833, true), (2817, true), (4134, true), (5126, true), (674, true), (1666, true), (4172, true), (6156, true), (356, true), (2340, true), (1348, true), (3332, true), (4248, true), (712, true), (2696, true), (432, true), (1424, true)]
private def candsC5_3Lit : List (ℕ × Bool) := [(515, false), (273, false), (38, false), (1030, false), (76, false), (152, false), (2072, false), (4611, true), (4369, true), (833, true), (4134, true), (5126, true), (674, true), (2594, true), (1666, true), (3586, true), (4172, true), (356, true), (1348, true), (4248, true), (6168, true), (712, true), (2632, true), (432, true), (2352, true), (1424, true), (3344, true)]

private lemma candsC5_0_eq : candsC5 baseC5_0 = candsC5_0Lit := by decide
private lemma candsC5_1_eq : candsC5 baseC5_1 = candsC5_1Lit := by decide
private lemma candsC5_2_eq : candsC5 baseC5_2 = candsC5_2Lit := by decide
private lemma candsC5_3_eq : candsC5 baseC5_3 = candsC5_3Lit := by decide

private lemma c5_case0_ok : checkK4CliquesAux (candsC5 baseC5_0) 4 false = true := by rw [candsC5_0_eq]; decide
private lemma c5_case1_ok : checkK4CliquesAux (candsC5 baseC5_1) 3 true = true := by rw [candsC5_1_eq]; decide
private lemma c5_case2_ok : checkK4CliquesAux (candsC5 baseC5_2) 2 false = true := by rw [candsC5_2_eq]; decide
private lemma c5_case3_ok : checkK4CliquesAux (candsC5 baseC5_3) 2 false = true := by rw [candsC5_3_eq]; decide

private lemma checkK4CliquesAux_sound (cands : List (ℕ × Bool)) (maxK4 : ℕ) (allowSol : Bool)
    (hchk : checkK4CliquesAux cands maxK4 allowSol = true)
    (i0 i1 i2 i3 : Fin cands.length) (h01 : i0.1 < i1.1) (h12 : i1.1 < i2.1) (h23 : i2.1 < i3.1)
    (hh01 : bHit1 cands[i0.1].1 cands[i1.1].1 = true)
    (hh02 : bHit1 cands[i0.1].1 cands[i2.1].1 = true)
    (hh03 : bHit1 cands[i0.1].1 cands[i3.1].1 = true)
    (hh12 : bHit1 cands[i1.1].1 cands[i2.1].1 = true)
    (hh13 : bHit1 cands[i1.1].1 cands[i3.1].1 = true)
    (hh23 : bHit1 cands[i2.1].1 cands[i3.1].1 = true)
    (hn4 : (if cands[i0.1].2 then 1 else 0) + (if cands[i1.1].2 then 1 else 0) +
           (if cands[i2.1].2 then 1 else 0) + (if cands[i3.1].2 then 1 else 0) ≤ maxK4) :
    allowSol = true ∧
      (([cands[i0.1].1, cands[i1.1].1, cands[i2.1].1, cands[i3.1].1].all fun m => solA.contains m) = true ∨
       ([cands[i0.1].1, cands[i1.1].1, cands[i2.1].1, cands[i3.1].1].all fun m => solB.contains m) = true) := by
  have hgo4 : ∀ (l : List (ℕ × Bool)) (p0 p1 p2 : ℕ × Bool) (n4 : ℕ),
      checkK4CliquesAux.go4 maxK4 allowSol p0 p1 p2 n4 l = true →
      ∀ (j : Fin l.length),
        n4 + (if l[j.1].2 then 1 else 0) ≤ maxK4 →
        bHit1 p0.1 l[j.1].1 = true → bHit1 p1.1 l[j.1].1 = true → bHit1 p2.1 l[j.1].1 = true →
        allowSol = true ∧
          (([p0.1, p1.1, p2.1, l[j.1].1].all fun m => solA.contains m) = true ∨
           ([p0.1, p1.1, p2.1, l[j.1].1].all fun m => solB.contains m) = true) := by
    intro l; induction l with
    | nil => intro _ _ _ _ _ j; exact absurd j.2 (by simp)
    | cons a t ih =>
      intro p0 p1 p2 n4 h j hle h0 h1 h2
      simp only [checkK4CliquesAux.go4, Bool.and_eq_true] at h
      rcases j with ⟨_ | j', hj'⟩
      · simp only [List.getElem_cons_zero] at hle h0 h1 h2 ⊢
        have hok := h.1
        rw [if_neg (by omega), if_neg (by simp [h0, h1, h2])] at hok
        cases has : allowSol
        · rw [has] at hok; simp at hok
        · rw [has] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hok
          exact ⟨rfl, hok⟩
      · exact ih p0 p1 p2 n4 h.2 ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ hle h0 h1 h2
  have hgo3 : ∀ (l : List (ℕ × Bool)) (p0 p1 : ℕ × Bool) (n4 : ℕ),
      checkK4CliquesAux.go3 maxK4 allowSol p0 p1 n4 l = true →
      ∀ (j2 j3 : Fin l.length), j2.1 < j3.1 →
        n4 + (if l[j2.1].2 then 1 else 0) + (if l[j3.1].2 then 1 else 0) ≤ maxK4 →
        bHit1 p0.1 l[j2.1].1 = true → bHit1 p1.1 l[j2.1].1 = true →
        bHit1 p0.1 l[j3.1].1 = true → bHit1 p1.1 l[j3.1].1 = true → bHit1 l[j2.1].1 l[j3.1].1 = true →
        allowSol = true ∧
          (([p0.1, p1.1, l[j2.1].1, l[j3.1].1].all fun m => solA.contains m) = true ∨
           ([p0.1, p1.1, l[j2.1].1, l[j3.1].1].all fun m => solB.contains m) = true) := by
    intro l; induction l with
    | nil => intro _ _ _ _ j2; exact absurd j2.2 (by simp)
    | cons a t ih =>
      intro p0 p1 n4 h j2 j3 hlt hle h02 h12' h03 h13' h23'
      simp only [checkK4CliquesAux.go3, Bool.and_eq_true] at h
      rcases j2 with ⟨_ | k2, hk2⟩ <;> rcases j3 with ⟨_ | k3, hk3⟩
      · simp only [Fin.val_mk] at hlt; omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle h02 h12' h03 h13' h23' ⊢
        have hok := h.1
        have hcond : ¬ (n4 + (if a.2 then 1 else 0) > maxK4 || !(bHit1 p0.1 a.1 && bHit1 p1.1 a.1)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
          push Not; refine ⟨by omega, ?_⟩
          rw [h02, h12']; simp
        rw [if_neg hcond] at hok
        exact hgo4 t p0 p1 a (n4 + if a.2 then 1 else 0) hok ⟨k3, Nat.lt_of_succ_lt_succ hk3⟩ hle h03 h13' h23'
      · simp only [Fin.val_mk] at hlt; omega
      · exact ih p0 p1 n4 h.2 ⟨k2, Nat.lt_of_succ_lt_succ hk2⟩ ⟨k3, Nat.lt_of_succ_lt_succ hk3⟩
          (Nat.lt_of_succ_lt_succ hlt) hle h02 h12' h03 h13' h23'
  have hgo2 : ∀ (l : List (ℕ × Bool)) (p0 : ℕ × Bool) (n4 : ℕ),
      checkK4CliquesAux.go2 maxK4 allowSol p0 n4 l = true →
      ∀ (j1 j2 j3 : Fin l.length), j1.1 < j2.1 → j2.1 < j3.1 →
        n4 + (if l[j1.1].2 then 1 else 0) + (if l[j2.1].2 then 1 else 0) + (if l[j3.1].2 then 1 else 0) ≤ maxK4 →
        bHit1 p0.1 l[j1.1].1 = true → bHit1 p0.1 l[j2.1].1 = true → bHit1 p0.1 l[j3.1].1 = true →
        bHit1 l[j1.1].1 l[j2.1].1 = true → bHit1 l[j1.1].1 l[j3.1].1 = true → bHit1 l[j2.1].1 l[j3.1].1 = true →
        allowSol = true ∧
          (([p0.1, l[j1.1].1, l[j2.1].1, l[j3.1].1].all fun m => solA.contains m) = true ∨
           ([p0.1, l[j1.1].1, l[j2.1].1, l[j3.1].1].all fun m => solB.contains m) = true) := by
    intro l; induction l with
    | nil => intro _ _ _ j1; exact absurd j1.2 (by simp)
    | cons a t ih =>
      intro p0 n4 h j1 j2 j3 h12' h23' hle h01' h02' h03' hh12' hh13' hh23'
      simp only [checkK4CliquesAux.go2, Bool.and_eq_true] at h
      rcases j1 with ⟨_ | k1, hk1⟩ <;> rcases j2 with ⟨_ | k2, hk2⟩ <;> rcases j3 with ⟨_ | k3, hk3⟩
      · simp only [Fin.val_mk] at h12'; omega
      · simp only [Fin.val_mk] at h12'; omega
      · simp only [Fin.val_mk] at h23'; omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle h01' h02' h03' hh12' hh13' hh23' ⊢
        have hok := h.1
        have hcond : ¬ (n4 + (if a.2 then 1 else 0) > maxK4 || !bHit1 p0.1 a.1) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          push Not; exact ⟨by omega, by rw [h01']; decide⟩
        rw [if_neg hcond] at hok
        exact hgo3 t p0 a (n4 + if a.2 then 1 else 0) hok
          ⟨k2, Nat.lt_of_succ_lt_succ hk2⟩ ⟨k3, Nat.lt_of_succ_lt_succ hk3⟩
          (Nat.lt_of_succ_lt_succ h23') hle h02' hh12' h03' hh13' hh23'
      · simp only [Fin.val_mk] at h12'; omega
      · simp only [Fin.val_mk] at h12'; omega
      · simp only [Fin.val_mk] at h23'; omega
      · exact ih p0 n4 h.2 ⟨k1, Nat.lt_of_succ_lt_succ hk1⟩ ⟨k2, Nat.lt_of_succ_lt_succ hk2⟩ ⟨k3, Nat.lt_of_succ_lt_succ hk3⟩
          (Nat.lt_of_succ_lt_succ h12') (Nat.lt_of_succ_lt_succ h23') hle h01' h02' h03' hh12' hh13' hh23'
  have hgo1 : ∀ (l : List (ℕ × Bool)),
      checkK4CliquesAux.go1 maxK4 allowSol l = true →
      ∀ (j0 j1 j2 j3 : Fin l.length), j0.1 < j1.1 → j1.1 < j2.1 → j2.1 < j3.1 →
        (if l[j0.1].2 then 1 else 0) + (if l[j1.1].2 then 1 else 0) +
        (if l[j2.1].2 then 1 else 0) + (if l[j3.1].2 then 1 else 0) ≤ maxK4 →
        bHit1 l[j0.1].1 l[j1.1].1 = true → bHit1 l[j0.1].1 l[j2.1].1 = true → bHit1 l[j0.1].1 l[j3.1].1 = true →
        bHit1 l[j1.1].1 l[j2.1].1 = true → bHit1 l[j1.1].1 l[j3.1].1 = true → bHit1 l[j2.1].1 l[j3.1].1 = true →
        allowSol = true ∧
          (([l[j0.1].1, l[j1.1].1, l[j2.1].1, l[j3.1].1].all fun m => solA.contains m) = true ∨
           ([l[j0.1].1, l[j1.1].1, l[j2.1].1, l[j3.1].1].all fun m => solB.contains m) = true) := by
    intro l; induction l with
    | nil => intro _ j0; exact absurd j0.2 (by simp)
    | cons a t ih =>
      intro h j0 j1 j2 j3 h01' h12' h23' hle hh01' hh02' hh03' hh12' hh13' hh23'
      simp only [checkK4CliquesAux.go1, Bool.and_eq_true] at h
      rcases j0 with ⟨_ | k0, hk0⟩ <;> rcases j1 with ⟨_ | k1, hk1⟩ <;> rcases j2 with ⟨_ | k2, hk2⟩ <;> rcases j3 with ⟨_ | k3, hk3⟩
      · simp only [Fin.val_mk] at h01'; omega
      · simp only [Fin.val_mk] at h01'; omega
      · simp only [Fin.val_mk] at h01'; omega
      · simp only [Fin.val_mk] at h01'; omega
      · simp only [Fin.val_mk] at h12'; omega
      · simp only [Fin.val_mk] at h12'; omega
      · simp only [Fin.val_mk] at h23'; omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle hh01' hh02' hh03' hh12' hh13' hh23' ⊢
        have hok := h.1
        rw [if_neg (by omega)] at hok
        exact hgo2 t a (if a.2 then 1 else 0) hok
          ⟨k1, Nat.lt_of_succ_lt_succ hk1⟩ ⟨k2, Nat.lt_of_succ_lt_succ hk2⟩ ⟨k3, Nat.lt_of_succ_lt_succ hk3⟩
          (Nat.lt_of_succ_lt_succ h12') (Nat.lt_of_succ_lt_succ h23') hle hh01' hh02' hh03' hh12' hh13' hh23'
      all_goals try (simp only [Fin.val_mk] at h01' h12' h23'; omega)
      exact ih h.2 ⟨k0, Nat.lt_of_succ_lt_succ hk0⟩ ⟨k1, Nat.lt_of_succ_lt_succ hk1⟩
        ⟨k2, Nat.lt_of_succ_lt_succ hk2⟩ ⟨k3, Nat.lt_of_succ_lt_succ hk3⟩
        (Nat.lt_of_succ_lt_succ h01') (Nat.lt_of_succ_lt_succ h12') (Nat.lt_of_succ_lt_succ h23')
        hle hh01' hh02' hh03' hh12' hh13' hh23'
  exact hgo1 cands hchk i0 i1 i2 i3 h01 h12 h23 hn4 hh01 hh02 hh03 hh12 hh13 hh23

-- Canonical base (baseC5_1 ++ solA) and its fixed 7-coloring [4, 4, 5, 5, 6, 0, 1, 2, 3]!
private def canonBase : List (ℕ × Fin 7) :=
  [(mk4 0 3 5 10, 4), (mk3 1 4 6, 4), (mk3 0 2 7, 5), (mk3 1 3 8, 5), (mk3 2 4 9, 6),
   (mk3 1 2 5, 0), (mk4 1 7 9 10, 1), (mk4 2 6 8 10, 2), (mk4 4 5 7 8, 3)]

private def canonBaseMasks : List ℕ := canonBase.map Prod.fst

private def ext3Canon : List ℕ :=
  allBlocks3.filter fun m => canonBaseMasks.all fun bm => bLin m bm

private def avMaskCanon (m : ℕ) : ℕ :=
  canonBase.foldl (fun acc p => if (m &&& p.1) != 0 then acc &&& (127 ^^^ (1 <<< p.2.1)) else acc) 127

private def pop7 (u : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i => acc + ((u >>> i) &&& 1)) 0

private def mSp7 : ℕ := mk3 0 8 9
private def mSp31 : ℕ := mk3 5 6 9
private def mSp28 : ℕ := mk3 4 10 11
private def mSp29 : ℕ := mk3 4 10 12

private def hasSpQuad (s : List ℕ) : Bool :=
  s.contains mSp7 && s.contains mSp31 && (s.contains mSp28 || s.contains mSp29)

private def checkHallSub (r : ℕ) (cand : List ℕ) : Bool :=
  match r with
  | 0 => cand.isEmpty
  | 1 => cand.all fun a => cand.all fun b => if a >= b || !bLin a b then true else hasSpQuad [a, b]
  | 2 => cand.all fun a => cand.all fun b =>
      if a >= b || !bLin a b then true
      else cand.all fun c => if b >= c || !bLin a c || !bLin b c then true else hasSpQuad [a, b, c]
  | _ => cand.all fun a => cand.all fun b =>
      if a >= b || !bLin a b then true
      else cand.all fun c =>
        if b >= c || !bLin a c || !bLin b c then true
        else cand.all fun d =>
          if c >= d || !bLin a d || !bLin b d || !bLin c d then true else hasSpQuad [a, b, c, d]

private def checkHallCanon (exts : List ℕ) : Bool :=
  (List.range 128).all fun u =>
    let r := pop7 u
    if r > 3 then true
    else
      let cand := exts.filter fun m => (avMaskCanon m &&& (127 ^^^ u)) == 0
      checkHallSub r cand

private def ext3CanonLit : List ℕ := [2051, 4099, 2065, 4113, 577, 2113, 4161, 769, 2305, 4353, 2561, 4609, 6145, 6146, 2060, 4108, 6148, 2072, 4120, 200, 584, 2120, 4168, 2184, 4232, 2568, 4616, 6152, 3088, 5136, 6160, 608, 2144, 4192, 2592, 4640, 6176, 2240, 4288, 2624, 4672, 6208, 6272, 2816, 4864, 6400, 6656, 7168]
private def ext3CanonAvLit : List (ℕ × ℕ) := [(2051, 76), (4099, 76), (2065, 7), (4113, 7), (577, 9), (2113, 75), (4161, 75), (769, 1), (2305, 67), (4353, 67), (2561, 13), (4609, 13), (6145, 79), (6146, 76), (2060, 10), (4108, 10), (6148, 26), (2072, 7), (4120, 7), (200, 65), (584, 9), (2120, 75), (4168, 75), (2184, 69), (4232, 69), (2568, 13), (4616, 13), (6152, 79), (3088, 33), (5136, 33), (6160, 39), (608, 32), (2144, 98), (4192, 98), (2592, 36), (4640, 36), (6176, 102), (2240, 65), (4288, 65), (2624, 41), (4672, 41), (6208, 107), (6272, 85), (2816, 17), (4864, 17), (6400, 83), (6656, 61), (7168, 105)]
private def hallCandListLit : List (ℕ × List ℕ) := [
  (0, []),
  (1, [769]),
  (2, []),
  (3, [769]),
  (4, []),
  (5, [769]),
  (6, []),
  (7, [2065, 4113, 769, 2072, 4120]),
  (8, []),
  (9, [577, 769, 584]),
  (10, [2060, 4108]),
  (11, [577, 769, 2060, 4108, 584]),
  (12, []),
  (13, [577, 769, 2561, 4609, 584, 2568, 4616]),
  (14, [2060, 4108]),
  (15, []),
  (16, []),
  (17, [769, 2816, 4864]),
  (18, []),
  (19, [769, 2816, 4864]),
  (20, []),
  (21, [769, 2816, 4864]),
  (22, []),
  (23, []),
  (24, []),
  (25, [577, 769, 584, 2816, 4864]),
  (26, [2060, 4108, 6148]),
  (27, []),
  (28, []),
  (29, []),
  (30, []),
  (31, []),
  (32, [608]),
  (33, [769, 3088, 5136, 608]),
  (34, [608]),
  (35, [769, 3088, 5136, 608]),
  (36, [608, 2592, 4640]),
  (37, [769, 3088, 5136, 608, 2592, 4640]),
  (38, [608, 2592, 4640]),
  (39, []),
  (40, [608]),
  (41, [577, 769, 584, 3088, 5136, 608, 2624, 4672]),
  (42, [2060, 4108, 608]),
  (43, []),
  (44, [608, 2592, 4640]),
  (45, []),
  (46, []),
  (47, []),
  (48, [608]),
  (49, [769, 3088, 5136, 608, 2816, 4864]),
  (50, [608]),
  (51, []),
  (52, [608, 2592, 4640]),
  (53, []),
  (54, []),
  (55, []),
  (56, [608]),
  (57, []),
  (58, []),
  (59, []),
  (60, []),
  (61, []),
  (62, []),
  (63, []),
  (64, []),
  (65, [769, 200, 2240, 4288]),
  (66, []),
  (67, [769, 2305, 4353, 200, 2240, 4288]),
  (68, []),
  (69, [769, 200, 2184, 4232, 2240, 4288]),
  (70, []),
  (71, []),
  (72, []),
  (73, [577, 769, 200, 584, 2240, 4288]),
  (74, [2060, 4108]),
  (75, []),
  (76, [2051, 4099, 6146]),
  (77, []),
  (78, []),
  (79, []),
  (80, []),
  (81, [769, 200, 2240, 4288, 2816, 4864]),
  (82, []),
  (83, []),
  (84, []),
  (85, []),
  (86, []),
  (87, []),
  (88, []),
  (89, []),
  (90, []),
  (91, []),
  (92, []),
  (93, []),
  (94, []),
  (95, []),
  (96, [608]),
  (97, [769, 200, 3088, 5136, 608, 2240, 4288]),
  (98, [608, 2144, 4192]),
  (99, []),
  (100, [608, 2592, 4640]),
  (101, []),
  (102, []),
  (103, []),
  (104, [608]),
  (105, []),
  (106, []),
  (107, []),
  (108, []),
  (109, []),
  (110, []),
  (111, []),
  (112, [608]),
  (113, []),
  (114, []),
  (115, []),
  (116, []),
  (117, []),
  (118, []),
  (119, []),
  (120, []),
  (121, []),
  (122, []),
  (123, []),
  (124, []),
  (125, []),
  (126, []),
  (127, [])
]

private lemma ext3Canon_eq : ext3Canon = ext3CanonLit := by decide

private lemma ext3CanonAv_eq :
    ext3CanonLit.map (fun m => (m, avMaskCanon m)) = ext3CanonAvLit := by decide

private lemma hallCand_eq :
    (List.range 128).map (fun u =>
      (u, if pop7 u > 3 then [] else (ext3CanonAvLit.filter fun q => (q.2 &&& (127 ^^^ u)) == 0).map Prod.fst)) =
    hallCandListLit := by decide

private lemma hall_canon_lit_ok :
    hallCandListLit.all (fun p => if pop7 p.1 > 3 then true else checkHallSub (pop7 p.1) p.2) = true := by decide

private lemma hall_canon_ok : checkHallCanon ext3Canon = true := by
  unfold checkHallCanon
  rw [ext3Canon_eq, List.all_eq_true]
  intro u hu
  have hmem : (u, if pop7 u > 3 then [] else (ext3CanonAvLit.filter fun q => (q.2 &&& (127 ^^^ u)) == 0).map Prod.fst) ∈ hallCandListLit := by
    rw [← hallCand_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  have hok := List.all_eq_true.mp hall_canon_lit_ok _ hmem
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with h
  · rfl
  · have hfilt : (ext3CanonAvLit.filter fun q => (q.2 &&& (127 ^^^ u)) == 0).map Prod.fst =
        ext3CanonLit.filter fun m => (avMaskCanon m &&& (127 ^^^ u)) == 0 := by
      rw [← ext3CanonAv_eq, List.filter_map, List.map_map]; simp [Function.comp_def]
    rw [hfilt] at hok
    exact hok

private lemma free_outside05_ok :
    ext3Canon.all (fun m =>
      if m == mSp7 || m == mSp31 || m == mSp28 || m == mSp29 then true
      else (avMaskCanon m &&& (127 ^^^ 33)) != 0) = true := by
  rw [ext3Canon_eq, List.all_eq_true]
  intro m hm
  have hok_lit : ext3CanonAvLit.all (fun q =>
      if q.1 == mSp7 || q.1 == mSp31 || q.1 == mSp28 || q.1 == mSp29 then true
      else (q.2 &&& (127 ^^^ 33)) != 0) = true := by decide
  exact List.all_eq_true.mp hok_lit (m, avMaskCanon m) (by rw [← ext3CanonAv_eq]; exact List.mem_map.mpr ⟨m, hm, rfl⟩)

private lemma avMaskCanon_spec (m : ℕ) (c : Fin 7) :
    (avMaskCanon m).testBit c.1 = true ↔ ∀ p ∈ canonBase, (m &&& p.1) ≠ 0 → p.2 ≠ c := by
  have hfold : ∀ (l : List (ℕ × Fin 7)) (init : ℕ),
      (l.foldl (fun acc p => if (m &&& p.1) != 0 then acc &&& (127 ^^^ (1 <<< p.2.1)) else acc) init).testBit c.1 = true ↔
      (init.testBit c.1 = true ∧ ∀ p ∈ l, (m &&& p.1) ≠ 0 → p.2 ≠ c) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, ih]
      have h127 : (127 : ℕ).testBit c.1 = true := by fin_cases c <;> decide
      by_cases hne : (m &&& a.1) = 0
      · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
        tauto
      · have hb : ((m &&& a.1) != 0) = true := bne_iff_ne.mpr hne
        simp only [hb, ↓reduceIte, Nat.testBit_and, Nat.testBit_xor, h127, testBit_one_shl,
          Bool.and_eq_true, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not,
          List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨hi, hca⟩, ht⟩; refine ⟨hi, fun _ => fun heq => hca (congrArg Fin.val heq), ht⟩
        · rintro ⟨hi, ha, ht⟩; exact ⟨⟨hi, fun hval => ha hne (Fin.ext hval)⟩, ht⟩
  have h127 : (127 : ℕ).testBit c.1 = true := by fin_cases c <;> decide
  unfold avMaskCanon; rw [hfold canonBase 127]; simp [h127]

private lemma shr_and1_eq_testBit (x k : ℕ) : ((x >>> k) &&& 1 == 1) = x.testBit k := by
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]

private lemma testBit_sum_shl {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    (∑ i ∈ S, 1 <<< i.1).testBit k.1 = decide (k ∈ S) := by
  have hsum : ∑ i ∈ S, (1 <<< i.1) =
      (∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1) +
      (if k ∈ S then 2 ^ k.1 else 0) +
      (∑ i ∈ S.filter (fun i => k.1 < i.1), 2 ^ i.1) := by
    have h1 : ∑ i ∈ S, (1 <<< i.1) = ∑ i ∈ S, 2 ^ i.1 :=
      sum_congr rfl fun i _ => by rw [Nat.shiftLeft_eq, one_mul]
    rw [h1]
    have hpart : S = S.filter (fun i => i.1 < k.1) ∪ (S.filter (fun i => i = k) ∪ S.filter (fun i => k.1 < i.1)) := by
      ext i; simp only [mem_union, mem_filter]
      constructor
      · intro hi
        rcases lt_trichotomy i.1 k.1 with hlt | heq | hgt
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr (Or.inl ⟨hi, Fin.ext heq⟩)
        · exact Or.inr (Or.inr ⟨hi, hgt⟩)
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hd1 : Disjoint (S.filter fun i => i.1 < k.1) (S.filter (fun i => i = k) ∪ S.filter (fun i => k.1 < i.1)) :=
      disjoint_left.mpr fun i h1 h2 => by
        have hlt := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with hm | hm
        · have heq := (mem_filter.mp hm).2; subst heq; omega
        · have hgt := (mem_filter.mp hm).2; omega
    have hd2 : Disjoint (S.filter fun i => i = k) (S.filter fun i => k.1 < i.1) :=
      disjoint_left.mpr fun i h1 h2 => by
        have heq := (mem_filter.mp h1).2; subst heq; have hgt := (mem_filter.mp h2).2; omega
    conv_lhs => rw [hpart]
    rw [sum_union hd1, sum_union hd2, ← add_assoc]
    congr 1; congr 1
    by_cases hk : k ∈ S
    · have hfeq : S.filter (fun i => i = k) = {k} := by
        ext i; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
      rw [hfeq, sum_singleton, if_pos hk]
    · have hfeq : S.filter (fun i => i = k) = ∅ := by
        ext i; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hi heq; exact hk (heq ▸ hi)
      rw [hfeq, sum_empty, if_neg hk]
  have hlo : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 < 2 ^ k.1 := by
    have hsub : (S.filter fun i => i.1 < k.1).image Fin.val ⊆ Finset.range k.1 := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact mem_range.mpr (mem_filter.mp hi).2
    have h1 : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 =
        ∑ x ∈ (S.filter fun i => i.1 < k.1).image Fin.val, 2 ^ x := by
      rw [sum_image (fun a _ b _ h => Fin.ext h)]
    have h2 : ∑ x ∈ (S.filter fun i => i.1 < k.1).image Fin.val, 2 ^ x ≤ ∑ x ∈ Finset.range k.1, 2 ^ x :=
      sum_le_sum_of_subset hsub
    have hgeom : ∀ m : ℕ, ∑ x ∈ Finset.range m, 2 ^ x < 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, pow_succ]; omega
    exact lt_of_le_of_lt (h1 ▸ h2) (hgeom k.1)
  have hhi : 2 ^ (k.1 + 1) ∣ ∑ i ∈ S.filter (fun i => k.1 < i.1), 2 ^ i.1 :=
    Finset.dvd_sum fun i hi => Nat.pow_dvd_pow 2 (by have := (mem_filter.mp hi).2; omega)
  obtain ⟨Q, hQ⟩ := hhi
  rw [Nat.testBit_eq_decide_div_mod_eq, hsum, hQ, pow_succ]
  by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte, decide_true, decide_false]
  · have hdiv : (∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 + 2 ^ k.1 * 2 * Q) / 2 ^ k.1 = 1 + 2 * Q := by
      have : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 + 2 ^ k.1 * 2 * Q =
          ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 * (1 + 2 * Q) := by ring
      rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.1), Nat.div_eq_of_lt hlo, zero_add]
    rw [hdiv]; apply decide_eq_true; omega
  · have hdiv : (∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 0 + 2 ^ k.1 * 2 * Q) / 2 ^ k.1 = 2 * Q := by
      have : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 0 + 2 ^ k.1 * 2 * Q =
          ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 * (2 * Q) := by ring
      rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.1), Nat.div_eq_of_lt hlo, zero_add]
    rw [hdiv]; apply decide_eq_false; omega

private lemma pop7_eq_card (U : Finset (Fin 7)) : pop7 (∑ c ∈ U, 1 <<< c.1) = U.card := by
  set u := ∑ c ∈ U, 1 <<< c.1
  have hu_bit : ∀ c : Fin 7, (u >>> c.1) &&& 1 = if c ∈ U then 1 else 0 := by
    intro c
    have htest : u.testBit c.1 = decide (c ∈ U) := testBit_sum_shl U c
    have h1 := shr_and1_eq_testBit u c.1
    have h2 : (u >>> c.1) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
    by_cases hc : c ∈ U
    · rw [decide_eq_true hc] at htest; rw [if_pos hc]; exact beq_iff_eq.mp (h1.trans htest)
    · rw [decide_eq_false hc] at htest; rw [if_neg hc]
      have hne1 : (u >>> c.1) &&& 1 ≠ 1 := fun h => Bool.noConfusion ((beq_iff_eq.mpr h).symm.trans (h1.trans htest))
      omega
  unfold pop7
  have hsum : (List.range 7).foldl (fun acc i => acc + ((u >>> i) &&& 1)) 0 =
      ∑ c : Fin 7, ((u >>> c.1) &&& 1) := by
    rw [Fin.sum_univ_seven]; simp [List.range_succ]
  rw [hsum]
  calc ∑ c : Fin 7, ((u >>> c.1) &&& 1)
      = ∑ c : Fin 7, (if c ∈ U then 1 else 0) := sum_congr rfl fun c _ => hu_bit c
    _ = U.card := by simp

set_option maxHeartbeats 1200000 in
private lemma canon_base_7col (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (hbase : ∀ bm ∈ canonBaseMasks, ∃ B ∈ L.filter fun b => 3 ≤ b.card, maskOf B = bm) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  -- Base blocks in L3:
  let BaseF : Finset Block13 := L3.filter fun B => canonBaseMasks.contains (maskOf B)
  have hBase_card : BaseF.card = 9 := by
    have hinj : Set.InjOn maskOf ↑BaseF := fun a _ b _ h => maskOf_inj h
    have himg : BaseF.image maskOf = canonBaseMasks.toFinset := by
      ext m; simp only [mem_image, BaseF, mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨B, ⟨_, hm⟩, rfl⟩; exact List.mem_of_elem_eq_true hm
      · intro hm; obtain ⟨B, hBL3, hBm⟩ := hbase m hm
        exact ⟨B, ⟨hBL3, by simp [hBm, hm]⟩, hBm⟩
    have hc := card_image_of_injOn hinj
    rw [himg] at hc
    have h9 : canonBaseMasks.toFinset.card = 9 := by decide
    omega
  -- The 4 four-blocks of canonBaseMasks are already in BaseF, so EVERY block in E = L3 \ BaseF is a 3-block!
  let E : Finset Block13 := L3 \ BaseF
  have hE_le4 : E.card ≤ 4 := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun B : Block13 => canonBaseMasks.contains (maskOf B)) L3)
    dsimp only [E, BaseF, L3] at *; omega
  have hBase4_card : (BaseF.filter fun B => B.card = 4).card = 4 := by
    -- The 4 specific 4-blocks {0,3,5,10}, {1,7,9,10}, {2,6,8,10}, {4,5,7,8} are in BaseF!
    have h4m : ∀ (a b c d : Fin 13), mk4 a.1 b.1 c.1 d.1 ∈ canonBaseMasks →
        ({a, b, c, d} : Block13).card = 4 → ({a, b, c, d} : Block13) ∈ BaseF.filter fun B => B.card = 4 := by
      intro a b c d hmem hc4
      obtain ⟨B, hBL3, hBm⟩ := hbase _ hmem
      have hBeq : B = {a, b, c, d} := maskOf_inj (hBm.trans (maskOf_mk4 a b c d).symm)
      subst hBeq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hBL3, by rw [maskOf_mk4]; simp [hmem]⟩, hc4⟩
    let S4 : Finset Block13 := {{0, 3, 5, 10}, {1, 7, 9, 10}, {2, 6, 8, 10}, {4, 5, 7, 8}}
    have hS4_sub : S4 ⊆ BaseF.filter fun B => B.card = 4 := by
      intro B hB
      simp only [S4, mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact h4m 0 3 5 10 (by decide) (by decide)
      · exact h4m 1 7 9 10 (by decide) (by decide)
      · exact h4m 2 6 8 10 (by decide) (by decide)
      · exact h4m 4 5 7 8 (by decide) (by decide)
    have hS4_c : S4.card = 4 := by decide
    have hge : 4 ≤ (BaseF.filter fun B => B.card = 4).card := hS4_c ▸ card_le_card hS4_sub
    have hle : (BaseF.filter fun B => B.card = 4).card ≤ 4 :=
      (card_le_card fun B hB => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hB).1).1).1, (mem_filter.mp hB).2⟩).trans hn4
    omega
  have hE_card3 : ∀ B ∈ E, B.card = 3 := by
    intro B hBE
    have hBL3 := (mem_sdiff.mp hBE).1
    have hBnBase := (mem_sdiff.mp hBE).2
    have h3 := (mem_filter.mp hBL3).2
    have h4 := hb4 B (mem_filter.mp hBL3).1
    by_contra hne3
    have hB4 : B.card = 4 := by omega
    have hnot : B ∉ BaseF.filter fun X => X.card = 4 := fun h => hBnBase (mem_filter.mp h).1
    have hsub : insert B (BaseF.filter fun X => X.card = 4) ⊆ L.filter fun X => X.card = 4 :=
      insert_subset (mem_filter.mpr ⟨(mem_filter.mp hBL3).1, hB4⟩)
        (fun X hX => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hX).1).1).1, (mem_filter.mp hX).2⟩)
    have h5 := card_le_card hsub; rw [card_insert_of_notMem hnot, hBase4_card] at h5; omega
  have hE_ext3 : ∀ B ∈ E, maskOf B ∈ ext3Canon := by
    intro B hBE
    have hBL3 := (mem_sdiff.mp hBE).1
    have hBnBase := (mem_sdiff.mp hBE).2
    refine List.mem_filter.mpr ⟨mem_allBlocks3_of_card3 B (hE_card3 B hBE), List.all_eq_true.mpr ?_⟩
    intro bm hbm
    obtain ⟨A, hAL3, hAm⟩ := hbase bm hbm
    have hne : B ≠ A := fun h => hBnBase (h ▸ mem_filter.mpr ⟨hAL3, by simp [hAm, hbm]⟩)
    rw [← hAm]
    exact maskOf_bLin (hlin B (mem_filter.mp hBL3).1 A (mem_filter.mp hAL3).1 hne)
  -- Base coloring function on BaseF:
  let colB (B : Block13) : Fin 7 :=
    ((canonBase.find? fun p => p.1 == maskOf B).map Prod.snd).getD 0
  have hcolB_eq : ∀ p ∈ canonBase, ∀ B : Block13, maskOf B = p.1 → colB B = p.2 := by
    intro p hp B hBm
    dsimp only [colB]; rw [hBm]
    -- Direct decidable check on the 9 elements of canonBase!
    have hall : canonBase.all (fun q => (((canonBase.find? fun r => r.1 == q.1).map Prod.snd).getD 0) == q.2) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall p hp)
  have hcolB_proper : ∀ A ∈ BaseF, ∀ B ∈ BaseF, A ≠ B → (A ∩ B).Nonempty → colB A ≠ colB B := by
    intro A hA B hB hne hint
    have hAm : maskOf A ∈ canonBaseMasks := List.mem_of_elem_eq_true (mem_filter.mp hA).2
    have hBm : maskOf B ∈ canonBaseMasks := List.mem_of_elem_eq_true (mem_filter.mp hB).2
    obtain ⟨pA, hpA, hAp⟩ := List.mem_map.mp hAm
    obtain ⟨pB, hpB, hBp⟩ := List.mem_map.mp hBm
    rw [hcolB_eq pA hpA A hAp.symm, hcolB_eq pB hpB B hBp.symm]
    have hAB_ne : pA.1 ≠ pB.1 := fun h => hne (maskOf_inj (hAp.symm.trans (h.trans hBp)))
    have hAB_int : (pA.1 &&& pB.1) ≠ 0 := by
      intro h0
      have hd : Disjoint A B := bDisj_of_maskOf (by unfold bDisj; rw [← hAp, ← hBp, h0]; rfl)
      obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hprop : canonBase.all (fun p => canonBase.all fun q =>
        if p.1 == q.1 || (p.1 &&& q.1) == 0 then true else p.2 != q.2) = true := by decide
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hprop pA hpA) pB hpB
    rw [if_neg (by simp [hAB_ne, hAB_int])] at h1
    exact bne_iff_ne.mp h1
  -- Available colors for each B ∈ E:
  let avSet (B : Block13) : Finset (Fin 7) := Finset.univ.filter fun c => (avMaskCanon (maskOf B)).testBit c.1 = true
  have hav_ok : ∀ B ∈ E, ∀ c ∈ avSet B, ∀ A ∈ BaseF, (A ∩ B).Nonempty → colB A ≠ c := by
    intro B _ c hc A hA hint
    have hbit := (mem_filter.mp hc).2
    have hspec := (avMaskCanon_spec (maskOf B) c).mp hbit
    have hAm : maskOf A ∈ canonBaseMasks := List.mem_of_elem_eq_true (mem_filter.mp hA).2
    obtain ⟨pA, hpA, hAp⟩ := List.mem_map.mp hAm
    rw [hcolB_eq pA hpA A hAp.symm]
    refine hspec pA hpA ?_
    intro h0
    have hd : Disjoint B A := bDisj_of_maskOf (by unfold bDisj; rw [← hAp, h0]; rfl)
    obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_inter.mp hx).1
  -- Helper to assemble a 7-coloring of L3 from any valid coloring colE of E!
  have hassemble : (∃ colE : Block13 → Fin 7,
      (∀ B ∈ E, colE B ∈ avSet B) ∧
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → (A ∩ B).Nonempty → colE A ≠ colE B)) →
      ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    rintro ⟨colE, hEav, hEprop⟩
    refine ⟨fun X => if X.1 ∈ BaseF then colB X.1 else colE X.1, fun A B hne hint => ?_⟩
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    by_cases hA : A.1 ∈ BaseF <;> by_cases hB : B.1 ∈ BaseF
    · simp only [hA, hB, ↓reduceIte]; exact hcolB_proper A.1 hA B.1 hB hne1 hint
    · simp only [hA, hB, ↓reduceIte]
      have hBE : B.1 ∈ E := mem_sdiff.mpr ⟨B.2, hB⟩
      exact hav_ok B.1 hBE (colE B.1) (hEav B.1 hBE) A.1 hA hint
    · simp only [hA, hB, ↓reduceIte]
      have hAE : A.1 ∈ E := mem_sdiff.mpr ⟨A.2, hA⟩
      exact (hav_ok A.1 hAE (colE A.1) (hEav A.1 hAE) B.1 hB (by rwa [inter_comm])).symm
    · simp only [hA, hB, ↓reduceIte]
      exact hEprop A.1 (mem_sdiff.mpr ⟨A.2, hA⟩) B.1 (mem_sdiff.mpr ⟨B.2, hB⟩) hne1 hint
  apply hassemble
  -- Check Hall's condition on (E, avSet)!
  by_cases hHall : ∀ S ⊆ E, S.card ≤ (S.biUnion avSet).card
  · have hHall' : ∀ s : Finset ↑E, s.card ≤ (s.biUnion fun B : ↑E => avSet B.1).card := fun s => by
      have h1 := hHall (s.image Subtype.val) (fun x hx => by obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact y.2)
      rw [card_image_of_injective s Subtype.val_injective] at h1
      have h2 : (s.image Subtype.val).biUnion avSet = s.biUnion (fun B : ↑E => avSet B.1) := by
        ext c; simp only [mem_biUnion, mem_image]; exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hc⟩ => ⟨y, hy, hc⟩, fun ⟨y, hy, hc⟩ => ⟨y.1, ⟨y, hy, rfl⟩, hc⟩⟩
      rwa [h2] at h1
    obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun B : ↑E => avSet B.1)).mp hHall'
    exact ⟨fun B => if h : B ∈ E then f ⟨B, h⟩ else 0,
      fun B hB => by simp only [hB, ↓reduceDIte]; exact hfav ⟨B, hB⟩,
      fun A hA B hB hne _ => by
        simp only [hA, hB, ↓reduceDIte]
        exact fun h => hne (congrArg Subtype.val (hfinj h))⟩
  · push Not at hHall
    obtain ⟨S, hSE, hSlt⟩ := hHall
    let U := S.biUnion avSet
    have hU_le3 : U.card ≤ 3 := by
      have : S.card ≤ 4 := (card_le_card hSE).trans hE_le4
      dsimp only [U]; omega
    -- Define bitmask u of U: every B ∈ S has (avMaskCanon (maskOf B) &&& (127 ^^^ u)) = 0!
    let u := ∑ c ∈ U, 1 <<< c.1
    have hu_lt : u < 128 := by
      have hle : u ≤ ∑ c : Fin 7, 1 <<< c.1 := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h127 : ∑ c : Fin 7, 1 <<< c.1 = 127 := by decide
      omega
    have hu_pop : pop7 u = U.card := pop7_eq_card U
    have hu_bit : ∀ c : Fin 7, u.testBit c.1 = decide (c ∈ U) := testBit_sum_shl U
    let cand := ext3Canon.filter fun m => (avMaskCanon m &&& (127 ^^^ u)) == 0
    have hS_cand : ∀ B ∈ S, maskOf B ∈ cand := by
      intro B hBS
      refine List.mem_filter.mpr ⟨hE_ext3 B (hSE hBS), beq_iff_eq.mpr ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hk : k < 7
      · have h127 : (127 : ℕ).testBit k = true := by
          have : (⟨k, hk⟩ : Fin 7).1 = k := rfl; rw [← this]; generalize (⟨k, hk⟩ : Fin 7) = q; fin_cases q <;> decide
        rw [h127, Bool.true_xor]
        cases hav : (avMaskCanon (maskOf B)).testBit k
        · simp
        · have hcU : (⟨k, hk⟩ : Fin 7) ∈ U := mem_biUnion.mpr ⟨B, hBS, mem_filter.mpr ⟨mem_univ _, hav⟩⟩
          have hub := hu_bit ⟨k, hk⟩; simp [hcU] at hub
          rw [hub]; simp
      · have h127 : (127 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 127 < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega)))
        have hu0 : u.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : u < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h127, hu0]; simp
    -- By hall_canon_ok on u, S contains {mSp7, mSp31} and one of {mSp28, mSp29}!
    have hchk := List.all_eq_true.mp hall_canon_ok u (List.mem_range.mpr hu_lt)
    dsimp only at hchk
    rw [hu_pop, if_neg (by omega : ¬ U.card > 3)] at hchk
    -- Extract U.card + 1 distinct elements from S, sort their masks, and apply hchk!
    have hS_ge : U.card + 1 ≤ S.card := by dsimp only [U]; omega
    obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hS_ge
    have hTm_card : (T.image maskOf).card = U.card + 1 := by
      rw [card_image_of_injOn (fun a _ b _ h => maskOf_inj h), hTcard]
    have hTm_sub : ∀ m ∈ T.image maskOf, m ∈ cand := fun m hm => by
      obtain ⟨B, hBT, rfl⟩ := mem_image.mp hm; exact hS_cand B (hTS hBT)
    have hTm_lin : ∀ m1 ∈ T.image maskOf, ∀ m2 ∈ T.image maskOf, m1 ≠ m2 → bLin m1 m2 = true := fun m1 h1 m2 h2 hne => by
      obtain ⟨A, hAT, rfl⟩ := mem_image.mp h1; obtain ⟨B, hBT, rfl⟩ := mem_image.mp h2
      exact maskOf_bLin (hlin A (mem_filter.mp (mem_sdiff.mp (hSE (hTS hAT))).1).1
        B (mem_filter.mp (mem_sdiff.mp (hSE (hTS hBT))).1).1 (fun h => hne (congrArg maskOf h)))
    have hquad : mSp7 ∈ T.image maskOf ∧ mSp31 ∈ T.image maskOf ∧ (mSp28 ∈ T.image maskOf ∨ mSp29 ∈ T.image maskOf) := by
      have hlen : ((T.image maskOf).sort (· ≤ ·)).length = U.card + 1 := by rw [length_sort, hTm_card]
      have hnd : ((T.image maskOf).sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort (T.image maskOf)
      have hmem_sort : ∀ x, x ∈ (T.image maskOf).sort (· ≤ ·) ↔ x ∈ T.image maskOf := fun x => mem_sort (· ≤ ·)
      rcases (by omega : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3) with h0 | h1 | h2 | h3
      · rw [h0] at hchk hlen
        match hs : (T.image maskOf).sort (· ≤ ·) with
        | [a] =>
          have ha := hTm_sub a ((hmem_sort a).mp (hs ▸ by simp))
          simp only [checkHallSub, List.isEmpty_iff] at hchk
          dsimp only [cand] at ha; rw [hchk] at ha; simp at ha
        | [] => rw [hs] at hlen; simp at hlen
        | _ :: _ :: _ => rw [hs] at hlen; simp at hlen
      · rw [h1] at hchk hlen
        match hs : (T.image maskOf).sort (· ≤ ·) with
        | [a, b] =>
          rw [hs] at hnd
          have hab : a < b := List.pairwise_cons.mp hnd |>.1 b (by simp)
          have ha := hTm_sub a ((hmem_sort a).mp (hs ▸ by simp))
          have hb := hTm_sub b ((hmem_sort b).mp (hs ▸ by simp))
          have hlab := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) b ((hmem_sort b).mp (hs ▸ by simp)) (by omega)
          have hok := List.all_eq_true.mp (List.all_eq_true.mp hchk a ha) b hb
          rw [if_neg (by simp [hlab]; omega)] at hok
          simp [hasSpQuad] at hok
          rcases hok with ⟨⟨h7, h31⟩, h28 | h29⟩
          · exfalso
            have h3 : ({mSp7, mSp31, mSp28} : Finset ℕ) ⊆ {a, b} := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> assumption
            have hc := card_le_card h3; have h3c : ({mSp7, mSp31, mSp28} : Finset ℕ).card = 3 := by decide
            have h2c : ({a, b} : Finset ℕ).card ≤ 2 := card_le_two; omega
          · exfalso
            have h3 : ({mSp7, mSp31, mSp29} : Finset ℕ) ⊆ {a, b} := fun z hz => by
              simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> assumption
            have hc := card_le_card h3; have h3c : ({mSp7, mSp31, mSp29} : Finset ℕ).card = 3 := by decide
            have h2c : ({a, b} : Finset ℕ).card ≤ 2 := card_le_two; omega
        | [] => rw [hs] at hlen; simp at hlen
        | [_] => rw [hs] at hlen; simp at hlen
        | _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen
      · rw [h2] at hchk hlen
        match hs : (T.image maskOf).sort (· ≤ ·) with
        | [a, b, c] =>
          rw [hs] at hnd
          have hab : a < b := List.pairwise_cons.mp hnd |>.1 b (by simp)
          have hbc : b < c := List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2 |>.1 c (by simp)
          have ha := hTm_sub a ((hmem_sort a).mp (hs ▸ by simp))
          have hb := hTm_sub b ((hmem_sort b).mp (hs ▸ by simp))
          have hc := hTm_sub c ((hmem_sort c).mp (hs ▸ by simp))
          have hlab := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) b ((hmem_sort b).mp (hs ▸ by simp)) (by omega)
          have hlac := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) c ((hmem_sort c).mp (hs ▸ by simp)) (by omega)
          have hlbc := hTm_lin b ((hmem_sort b).mp (hs ▸ by simp)) c ((hmem_sort c).mp (hs ▸ by simp)) (by omega)
          have h1' := List.all_eq_true.mp (List.all_eq_true.mp hchk a ha) b hb
          rw [if_neg (by simp [hlab]; omega)] at h1'
          have hok := List.all_eq_true.mp h1' c hc
          rw [if_neg (by simp [hlac, hlbc]; omega)] at hok
          simp only [hasSpQuad, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
          refine ⟨(hmem_sort mSp7).mp (hs ▸ hok.1.1), (hmem_sort mSp31).mp (hs ▸ hok.1.2), ?_⟩
          rcases hok.2 with h28 | h29
          · exact Or.inl ((hmem_sort mSp28).mp (hs ▸ h28))
          · exact Or.inr ((hmem_sort mSp29).mp (hs ▸ h29))
        | [] => rw [hs] at hlen; simp at hlen
        | [_] => rw [hs] at hlen; simp at hlen
        | [_, _] => rw [hs] at hlen; simp at hlen
        | _ :: _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen
      · rw [h3] at hchk hlen
        match hs : (T.image maskOf).sort (· ≤ ·) with
        | [a, b, c, d] =>
          rw [hs] at hnd
          have hab : a < b := List.pairwise_cons.mp hnd |>.1 b (by simp)
          have hbc : b < c := List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2 |>.1 c (by simp)
          have hcd : c < d := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2).2 |>.1 d (by simp)
          have ha := hTm_sub a ((hmem_sort a).mp (hs ▸ by simp))
          have hb := hTm_sub b ((hmem_sort b).mp (hs ▸ by simp))
          have hc := hTm_sub c ((hmem_sort c).mp (hs ▸ by simp))
          have hd := hTm_sub d ((hmem_sort d).mp (hs ▸ by simp))
          have hlab := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) b ((hmem_sort b).mp (hs ▸ by simp)) (by omega)
          have hlac := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) c ((hmem_sort c).mp (hs ▸ by simp)) (by omega)
          have hlad := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) d ((hmem_sort d).mp (hs ▸ by simp)) (by omega)
          have hlbc := hTm_lin b ((hmem_sort b).mp (hs ▸ by simp)) c ((hmem_sort c).mp (hs ▸ by simp)) (by omega)
          have hlbd := hTm_lin b ((hmem_sort b).mp (hs ▸ by simp)) d ((hmem_sort d).mp (hs ▸ by simp)) (by omega)
          have hlcd := hTm_lin c ((hmem_sort c).mp (hs ▸ by simp)) d ((hmem_sort d).mp (hs ▸ by simp)) (by omega)
          have h1' := List.all_eq_true.mp (List.all_eq_true.mp hchk a ha) b hb
          rw [if_neg (by simp [hlab]; omega)] at h1'
          have h2' := List.all_eq_true.mp h1' c hc
          rw [if_neg (by simp [hlac, hlbc]; omega)] at h2'
          have hok := List.all_eq_true.mp h2' d hd
          rw [if_neg (by simp [hlad, hlbd, hlcd]; omega)] at hok
          simp only [hasSpQuad, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
          refine ⟨(hmem_sort mSp7).mp (hs ▸ hok.1.1), (hmem_sort mSp31).mp (hs ▸ hok.1.2), ?_⟩
          rcases hok.2 with h28 | h29
          · exact Or.inl ((hmem_sort mSp28).mp (hs ▸ h28))
          · exact Or.inr ((hmem_sort mSp29).mp (hs ▸ h29))
        | [] => rw [hs] at hlen; simp at hlen
        | [_] => rw [hs] at hlen; simp at hlen
        | [_, _] => rw [hs] at hlen; simp at hlen
        | [_, _, _] => rw [hs] at hlen; simp at hlen
        | _ :: _ :: _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen
    -- Now E contains B7 (mask mSp7), B31 (mask mSp31), and one of B28/B29 (mask mSp28/mSp29)!
    -- So E \ {B | maskOf B ∈ {mSp7, mSp31, mSp28, mSp29}} has card <= 1!
    let Sp : Finset Block13 := E.filter fun B =>
      maskOf B = mSp7 ∨ maskOf B = mSp31 ∨ maskOf B = mSp28 ∨ maskOf B = mSp29
    have hSp_ge3 : 3 ≤ Sp.card := by
      obtain ⟨h7m, h31m, h289⟩ := hquad
      obtain ⟨B7, hB7T, hB7eq⟩ := mem_image.mp h7m
      obtain ⟨B31, hB31T, hB31eq⟩ := mem_image.mp h31m
      rcases h289 with h28m | h29m
      · obtain ⟨B28, hB28T, hB28eq⟩ := mem_image.mp h28m
        have hsub : ({B7, B31, B28} : Finset Block13) ⊆ Sp := by
          intro X hX; simp only [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hSE (hTS hB7T), Or.inl hB7eq⟩
          · exact mem_filter.mpr ⟨hSE (hTS hB31T), Or.inr (Or.inl hB31eq)⟩
          · exact mem_filter.mpr ⟨hSE (hTS hB28T), Or.inr (Or.inr (Or.inl hB28eq))⟩
        have hne1 : B7 ≠ B31 := fun h => by have := hB7eq.symm.trans ((congrArg maskOf h).trans hB31eq); revert this; decide
        have hne2 : B7 ≠ B28 := fun h => by have := hB7eq.symm.trans ((congrArg maskOf h).trans hB28eq); revert this; decide
        have hne3 : B31 ≠ B28 := fun h => by have := hB31eq.symm.trans ((congrArg maskOf h).trans hB28eq); revert this; decide
        have h3c := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h3c; exact h3c
      · obtain ⟨B29, hB29T, hB29eq⟩ := mem_image.mp h29m
        have hsub : ({B7, B31, B29} : Finset Block13) ⊆ Sp := by
          intro X hX; simp only [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hSE (hTS hB7T), Or.inl hB7eq⟩
          · exact mem_filter.mpr ⟨hSE (hTS hB31T), Or.inr (Or.inl hB31eq)⟩
          · exact mem_filter.mpr ⟨hSE (hTS hB29T), Or.inr (Or.inr (Or.inr hB29eq))⟩
        have hne1 : B7 ≠ B31 := fun h => by have := hB7eq.symm.trans ((congrArg maskOf h).trans hB31eq); revert this; decide
        have hne2 : B7 ≠ B29 := fun h => by have := hB7eq.symm.trans ((congrArg maskOf h).trans hB29eq); revert this; decide
        have hne3 : B31 ≠ B29 := fun h => by have := hB31eq.symm.trans ((congrArg maskOf h).trans hB29eq); revert this; decide
        have h3c := card_le_card hsub; rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h3c; exact h3c
    have hRest_le1 : (E \ Sp).card ≤ 1 := by
      have hsub : Sp ⊆ E := filter_subset _ E
      have h1 := card_sdiff_add_card_eq_card hsub; omega
    -- Also mSp28 and mSp29 CANNOT both be in E (they share {4, 10}, so bLin mSp28 mSp29 = false)!
    have hnot_both2829 : ∀ A ∈ E, ∀ B ∈ E, maskOf A = mSp28 → maskOf B = mSp29 → False := fun A hA B hB h28 h29 => by
      have hne : A ≠ B := fun h => by have := h28.symm.trans ((congrArg maskOf h).trans h29); revert this; decide
      have hbl := maskOf_bLin (hlin A (mem_filter.mp (mem_sdiff.mp hA).1).1 B (mem_filter.mp (mem_sdiff.mp hB).1).1 hne)
      rw [h28, h29] at hbl; revert hbl; decide
    -- Every B ∈ E \ Sp has an available color outside {0, 5}!
    have hex_free : ∀ B ∈ E \ Sp, ∃ c : Fin 7, c ∈ avSet B ∧ c ≠ 0 ∧ c ≠ 5 := by
      intro B hBR
      have hBE := (mem_sdiff.mp hBR).1
      have hBnSp := (mem_sdiff.mp hBR).2
      have hne_sp : maskOf B ≠ mSp7 ∧ maskOf B ≠ mSp31 ∧ maskOf B ≠ mSp28 ∧ maskOf B ≠ mSp29 := by
        refine ⟨fun h => hBnSp (mem_filter.mpr ⟨hBE, Or.inl h⟩),
          fun h => hBnSp (mem_filter.mpr ⟨hBE, Or.inr (Or.inl h)⟩),
          fun h => hBnSp (mem_filter.mpr ⟨hBE, Or.inr (Or.inr (Or.inl h))⟩),
          fun h => hBnSp (mem_filter.mpr ⟨hBE, Or.inr (Or.inr (Or.inr h))⟩)⟩
      have hok := List.all_eq_true.mp free_outside05_ok (maskOf B) (hE_ext3 B hBE)
      rw [if_neg (by simp [hne_sp.1, hne_sp.2.1, hne_sp.2.2.1, hne_sp.2.2.2])] at hok
      have hne0 : (avMaskCanon (maskOf B) &&& (127 ^^^ 33)) ≠ 0 := bne_iff_ne.mp hok
      have hex_bit : ∃ c : Fin 7, (avMaskCanon (maskOf B) &&& (127 ^^^ 33)).testBit c.1 = true := by
        by_contra hall; push Not at hall
        apply hne0; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit]
        by_cases hk : k < 7
        · exact Bool.eq_false_iff.mpr (hall ⟨k, hk⟩)
        · rw [Nat.testBit_and]
          have h0 : (127 ^^^ 33 : ℕ).testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : (127 ^^^ 33) < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [h0, Bool.and_false]
      obtain ⟨c, hc⟩ := hex_bit
      rw [Nat.testBit_and, Bool.and_eq_true] at hc
      refine ⟨c, mem_filter.mpr ⟨mem_univ c, hc.1⟩, ?_, ?_⟩
      · intro h0; subst h0; exact absurd hc.2 (by decide)
      · intro h5; subst h5; exact absurd hc.2 (by decide)
    -- Explicit coloring of E: mSp7 -> 0, mSp31/mSp28/mSp29 -> 5, unique rest B -> its free color outside {0, 5}!
    let colE (B : Block13) : Fin 7 :=
      if maskOf B = mSp7 then 0
      else if maskOf B = mSp31 ∨ maskOf B = mSp28 ∨ maskOf B = mSp29 then 5
      else if h : B ∈ E \ Sp then (hex_free B h).choose else 0
    refine ⟨colE, ?_, ?_⟩
    · intro B hBE
      dsimp only [colE]
      split_ifs with h1 h2 h3
      · refine mem_filter.mpr ⟨mem_univ 0, ?_⟩; rw [h1]; decide
      · refine mem_filter.mpr ⟨mem_univ 5, ?_⟩
        rcases h2 with h2 | h2 | h2 <;> (rw [h2]; decide)
      · exact (hex_free B h3).choose_spec.1
      · exfalso; apply h3; refine mem_sdiff.mpr ⟨hBE, fun h => ?_⟩
        rcases (mem_filter.mp h).2 with h' | h' | h' | h'
        · exact h1 h'
        · exact h2 (Or.inl h')
        · exact h2 (Or.inr (Or.inl h'))
        · exact h2 (Or.inr (Or.inr h'))
    · intro A hA B hB hne hint heq
      dsimp only [colE] at heq
      have hA_ne_B_m : maskOf A ≠ maskOf B := fun h => hne (maskOf_inj h)
      split_ifs at heq with hA1 hB1 hB2 hB3 hA2 hB1' hB2' hB3' hA3 hB1'' hB2'' hB3''
      · exact hA_ne_B_m (hA1.trans hB1.symm)
      · revert heq; decide
      · exact (hex_free B hB3).choose_spec.2.1 heq.symm
      · exfalso; apply hB3; refine mem_sdiff.mpr ⟨hB, fun h => ?_⟩
        rcases (mem_filter.mp h).2 with h' | h' | h' | h'
        · exact hB1 h'
        · exact hB2 (Or.inl h')
        · exact hB2 (Or.inr (Or.inl h'))
        · exact hB2 (Or.inr (Or.inr h'))
      · revert heq; decide
      · -- Both A and B have mask in {mSp31, mSp28, mSp29}!
        rcases hA2 with hA' | hA' | hA' <;> rcases hB2' with hB' | hB' | hB'
        · exact hA_ne_B_m (hA'.trans hB'.symm)
        · have hd : Disjoint A B := bDisj_of_maskOf (by rw [hA', hB']; decide)
          obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · have hd : Disjoint A B := bDisj_of_maskOf (by rw [hA', hB']; decide)
          obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · have hd : Disjoint A B := bDisj_of_maskOf (by rw [hA', hB']; decide)
          obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hA_ne_B_m (hA'.trans hB'.symm)
        · exact hnot_both2829 A hA B hB hA' hB'
        · have hd : Disjoint A B := bDisj_of_maskOf (by rw [hA', hB']; decide)
          obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hnot_both2829 B hB A hA hB' hA'
        · exact hA_ne_B_m (hA'.trans hB'.symm)
      · exact (hex_free B hB3').choose_spec.2.2 heq.symm
      · exfalso; apply hB3'; refine mem_sdiff.mpr ⟨hB, fun h => ?_⟩
        rcases (mem_filter.mp h).2 with h' | h' | h' | h'
        · exact hB1' h'
        · exact hB2' (Or.inl h')
        · exact hB2' (Or.inr (Or.inl h'))
        · exact hB2' (Or.inr (Or.inr h'))
      · exact (hex_free A hA3).choose_spec.2.1 heq
      · exact (hex_free A hA3).choose_spec.2.2 heq
      · exact hne (card_le_one.mp hRest_le1 A hA3 B hB3'')
      · exfalso; apply hB3''; refine mem_sdiff.mpr ⟨hB, fun h => ?_⟩
        rcases (mem_filter.mp h).2 with h' | h' | h' | h'
        · exact hB1'' h'
        · exact hB2'' (Or.inl h')
        · exact hB2'' (Or.inr (Or.inl h'))
        · exact hB2'' (Or.inr (Or.inr h'))
      all_goals
        exfalso; apply hA3; refine mem_sdiff.mpr ⟨hA, fun h => ?_⟩
        rcases (mem_filter.mp h).2 with h' | h' | h' | h'
        · exact hA1 h'
        · exact hA2 (Or.inl h')
        · exact hA2 (Or.inr (Or.inl h'))
        · exact hA2 (Or.inr (Or.inr h'))

-- Permutation extension helper: extend an injection v : Fin k -> Fin 13 to an Equiv (Fin 13 ≃ Fin 13)
private lemma exists_perm_of_inj {k : ℕ} (hk : k ≤ 13) (v : Fin k → Fin 13) (hv : Function.Injective v) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin k, σ ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = v i := by
  let S : Block13 := Finset.univ.image v
  let rest : List (Fin 13) := (List.finRange 13).filter fun x => !decide (x ∈ S)
  have hS_card : S.card = k := by rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  have hrest_nd : rest.Nodup := (List.nodup_finRange 13).filter _
  have hrest_len : rest.length = 13 - k := by
    have hto : rest.toFinset = Finset.univ \ S := by
      ext x; simp only [rest, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.not_eq_true', decide_eq_false_iff_not, mem_sdiff, mem_univ]
    have h1 := List.toFinset_card_of_nodup hrest_nd
    rw [hto, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS_card] at h1
    omega
  let f : Fin 13 → Fin 13 := fun x =>
    if h : x.1 < k then v ⟨x.1, h⟩
    else rest[x.1 - k]'(by omega)
  have hf_inj : Function.Injective f := by
    intro x y hxy; apply Fin.ext
    dsimp only [f] at hxy
    by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
    · simp only [hx, hy, ↓reduceDIte] at hxy; exact congrArg (fun z : Fin k => z.1) (hv hxy)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm : rest[y.1 - k]'(by omega) ∈ rest := List.getElem_mem _
      have hnotS := (List.mem_filter.mp hm).2
      rw [← hxy] at hnotS
      have hinS : v ⟨x.1, hx⟩ ∈ S := mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, rfl⟩
      simp [hinS] at hnotS
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm : rest[x.1 - k]'(by omega) ∈ rest := List.getElem_mem _
      have hnotS := (List.mem_filter.mp hm).2
      rw [hxy] at hnotS
      have hinS : v ⟨y.1, hy⟩ ∈ S := mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, rfl⟩
      simp [hinS] at hnotS
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have heq := (List.Nodup.getElem_inj_iff hrest_nd).mp hxy
      omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i => ?_⟩
  simp [Equiv.ofBijective_apply, f, i.2]

-- Transporting 7-colorability across an Equiv σ : Fin 13 ≃ Fin 13
private lemma transport_7col (P Q : Finset Block13) (σ : Fin 13 ≃ Fin 13)
    (hQ : ∀ b ∈ P, b.image σ.symm ∈ Q)
    (hcol : ∃ c3 : ↑Q → Fin 7, ∀ A B : ↑Q, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c3 : ↑P → Fin 7, ∀ A B : ↑P, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  obtain ⟨c3, hc3⟩ := hcol
  refine ⟨fun X => c3 ⟨X.1.image σ.symm, hQ X.1 X.2⟩, fun A B hne hint => ?_⟩
  refine hc3 ⟨A.1.image σ.symm, hQ A.1 A.2⟩ ⟨B.1.image σ.symm, hQ B.1 B.2⟩ ?_ ?_
  · intro heq; apply hne; apply Subtype.ext
    have h1 := congrArg Subtype.val heq; dsimp only at h1
    ext x
    constructor
    · intro hx
      have : σ.symm x ∈ B.1.image σ.symm := h1 ▸ mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
    · intro hx
      have : σ.symm x ∈ A.1.image σ.symm := h1.symm ▸ mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
  · obtain ⟨x, hx⟩ := hint
    exact ⟨σ.symm x, mem_inter.mpr ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩,
      mem_image.mpr ⟨x, (mem_inter.mp hx).2, rfl⟩⟩⟩

set_option maxHeartbeats 2400000 in
private lemma C5_K4_7col_of_n4_le_4 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (c : Fin 5 → Block13) (hcL : ∀ i, c i ∈ L.filter fun b => 3 ≤ b.card)
    (hcinj : Function.Injective c)
    (hc_disj : ∀ i : Fin 5, Disjoint (c i) (c (i + 1)))
    (hc_inter : ∀ i : Fin 5, (c i ∩ c (i + 2)).Nonempty)
    (K : Finset Block13) (hKL : K ⊆ L.filter fun b => 3 ≤ b.card)
    (hK4 : K.card = 4)
    (hKdisjC : ∀ k ∈ K, ∀ i : Fin 5, k ≠ c i)
    (hKint : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hKhit : ∀ k ∈ K, ∀ i : Fin 5, (k ∩ c i).Nonempty) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  -- Step 1: Prove K4.card >= 2 (hence C4.card <= 2)!
  let p0 (i : Fin 5) : Fin 13 := (hc_inter i).choose
  have hp0_1 : ∀ i : Fin 5, p0 i ∈ c i := fun i => (mem_inter.mp (hc_inter i).choose_spec).1
  have hp0_2 : ∀ i : Fin 5, p0 i ∈ c (i + 2) := fun i => (mem_inter.mp (hc_inter i).choose_spec).2
  have hno3_C : ∀ v : Fin 13, ∀ i j l : Fin 5, i ≠ j → i ≠ l → j ≠ l → v ∈ c i → v ∈ c j → v ∈ c l → False := by
    intro v i j l hij hil hjl hvi hvj hvl
    have hex : (j = i + 1 ∨ i = j + 1) ∨ (l = i + 1 ∨ i = l + 1) ∨ (l = j + 1 ∨ j = l + 1) :=
      (by decide : ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
        (b = a + 1 ∨ a = b + 1) ∨ (d = a + 1 ∨ a = d + 1) ∨ (d = b + 1 ∨ b = d + 1)) i j l hij hil hjl
    rcases hex with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact disjoint_left.mp (hc_disj i) hvi hvj
    · exact disjoint_left.mp (hc_disj j) hvj hvi
    · exact disjoint_left.mp (hc_disj i) hvi hvl
    · exact disjoint_left.mp (hc_disj l) hvl hvi
    · exact disjoint_left.mp (hc_disj j) hvj hvl
    · exact disjoint_left.mp (hc_disj l) hvl hvj
  have hp0_inj : Function.Injective p0 := by
    intro i j heq; by_contra hij
    have hi2 : i ≠ i + 2 := by fin_cases i <;> decide
    by_cases hj1 : j = i + 2
    · have hj2 : j + 2 ≠ i := by subst hj1; fin_cases i <;> decide
      have hj2' : j + 2 ≠ i + 2 := by subst hj1; fin_cases i <;> decide
      exact hno3_C (p0 i) i (i + 2) (j + 2) hi2 hj2.symm hj2'.symm (hp0_1 i) (hp0_2 i) (heq ▸ hp0_2 j)
    · exact hno3_C (p0 i) i (i + 2) j hi2 hij (fun h => hj1 h.symm) (hp0_1 i) (hp0_2 i) (heq ▸ hp0_1 j)
  have hp0_mem_c : ∀ i j : Fin 5, p0 j ∈ c i ↔ j = i ∨ j + 2 = i := fun i j => by
    constructor
    · intro hmem; by_contra hne; push Not at hne
      have hj2 : j ≠ j + 2 := by fin_cases j <;> decide
      exact hno3_C (p0 j) j (j + 2) i hj2 hne.1 hne.2 (hp0_1 j) (hp0_2 j) hmem
    · rintro (rfl | rfl); exact hp0_1 j; exact hp0_2 j
  have hK_no_adj_p : ∀ k ∈ K, ∀ j : Fin 5, ¬ (p0 j ∈ k ∧ p0 (j + 2) ∈ k) := fun k hk j ⟨h1, h2⟩ => by
    have hsub : ({p0 j, p0 (j + 2)} : Block13) ⊆ k ∩ c (j + 2) := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨h1, hp0_2 j⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h2, hp0_1 (j + 2)⟩
    have hne : p0 j ≠ p0 (j + 2) := fun h => by have := hp0_inj h; revert this; fin_cases j <;> decide
    have h2c : 2 ≤ (k ∩ c (j + 2)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
    have h1c := hlin k (mem_filter.mp (hKL hk)).1 (c (j + 2)) (mem_filter.mp (hcL (j + 2))).1 (hKdisjC k hk (j + 2))
    omega
  let P0 : Block13 := Finset.univ.image p0
  have hv_uniq_c : ∀ v : Fin 13, v ∉ P0 → ∀ i j : Fin 5, v ∈ c i → v ∈ c j → i = j := by
    intro v hvP i j hvi hvj; by_contra hij
    have hnot_adj : j ≠ i + 1 ∧ i ≠ j + 1 := ⟨fun h => disjoint_left.mp (hc_disj i) hvi (h ▸ hvj),
      fun h => disjoint_left.mp (hc_disj j) hvj (h ▸ hvi)⟩
    have hdist2 : j = i + 2 ∨ i = j + 2 :=
      (by decide : ∀ x y : Fin 5, x ≠ y → (y ≠ x + 1 ∧ x ≠ y + 1) → y = x + 2 ∨ x = y + 2) i j hij hnot_adj
    rcases hdist2 with rfl | rfl
    · have hvpi : v = p0 i := by
        by_contra hne
        have hsub : ({v, p0 i} : Block13) ⊆ c i ∩ c (i + 2) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hvi, hvj⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hp0_1 i, hp0_2 i⟩
        have h2c : 2 ≤ (c i ∩ c (i + 2)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hneC : c i ≠ c (i + 2) := fun h => by have := hcinj h; revert this; fin_cases i <;> decide
        have h1c := hlin (c i) (mem_filter.mp (hcL i)).1 (c (i + 2)) (mem_filter.mp (hcL (i + 2))).1 hneC; omega
      exact hvP (hvpi ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
    · have hvpj : v = p0 j := by
        by_contra hne
        have hsub : ({v, p0 j} : Block13) ⊆ c j ∩ c (j + 2) := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hvj, hvi⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hp0_1 j, hp0_2 j⟩
        have h2c : 2 ≤ (c j ∩ c (j + 2)).card := by have := card_le_card hsub; rw [card_pair hne] at this; exact this
        have hneC : c j ≠ c (j + 2) := fun h => by have := hcinj h; revert this; fin_cases j <;> decide
        have h1c := hlin (c j) (mem_filter.mp (hcL j)).1 (c (j + 2)) (mem_filter.mp (hcL (j + 2))).1 hneC; omega
      exact hvP (hvpj ▸ mem_image.mpr ⟨j, mem_univ j, rfl⟩)
  have hK3_chord : ∀ k ∈ K, k.card = 3 → ∃ a : Fin 5, p0 a ∈ k ∧ p0 (a + 1) ∈ k ∧
      ∃ x ∈ k, x ∉ P0 ∧ x ∈ c (a + 4) ∧ k = {p0 a, p0 (a + 1), x} := by
    intro k hk hk3
    have hcov5 : 5 ≤ ∑ x ∈ k, (Finset.univ.filter fun i : Fin 5 => x ∈ c i).card := by
      have hsub : (Finset.univ : Finset (Fin 5)) ⊆ k.biUnion fun x => Finset.univ.filter fun i : Fin 5 => x ∈ c i := by
        intro i _; obtain ⟨x, hx⟩ := hKhit k hk i
        exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨mem_univ i, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hsub).trans card_biUnion_le
      rwa [card_univ, Fintype.card_fin] at hle
    have hterm : ∀ x ∈ k, (Finset.univ.filter fun i : Fin 5 => x ∈ c i).card ≤ if x ∈ P0 then 2 else 1 := fun x _ => by
      split_ifs with hxP
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hxP
        have heq : (Finset.univ.filter fun i : Fin 5 => p0 j ∈ c i) = {j, j + 2} := by
          ext i; simp only [mem_filter, mem_univ, true_and, hp0_mem_c, mem_insert, mem_singleton]; tauto
        rw [heq]; exact (card_insert_le _ _).trans (by rw [card_singleton])
      · exact card_le_one.mpr fun i1 h1 i2 h2 => hv_uniq_c x hxP i1 i2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsum_le : ∑ x ∈ k, (if x ∈ P0 then 2 else 1) = (k ∩ P0).card + k.card := by
      have h1 : ∀ x ∈ k, (if x ∈ P0 then 2 else 1) = (if x ∈ P0 then 1 else 0) + 1 := fun x _ => by split_ifs <;> rfl
      rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter]
    have hkP_ge2 : 2 ≤ (k ∩ P0).card := by have := hcov5.trans (sum_le_sum hterm); rw [hsum_le, hk3] at this; omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (k ∩ P0).card)
    obtain ⟨j1, _, rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    obtain ⟨j2, _, rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    have hj12 : j1 ≠ j2 := fun h => huv (congrArg p0 h)
    have hnot2 : j2 ≠ j1 + 2 ∧ j1 ≠ j2 + 2 :=
      ⟨fun h => hK_no_adj_p k hk j1 ⟨(mem_inter.mp hu).1, h ▸ (mem_inter.mp hv).1⟩,
       fun h => hK_no_adj_p k hk j2 ⟨(mem_inter.mp hv).1, h ▸ (mem_inter.mp hu).1⟩⟩
    have hcons : j2 = j1 + 1 ∨ j1 = j2 + 1 :=
      (by decide : ∀ x y : Fin 5, x ≠ y → (y ≠ x + 2 ∧ x ≠ y + 2) → y = x + 1 ∨ x = y + 1) j1 j2 hj12 hnot2
    have hex_a : ∃ a : Fin 5, p0 a ∈ k ∧ p0 (a + 1) ∈ k := by
      rcases hcons with rfl | rfl
      · exact ⟨j1, (mem_inter.mp hu).1, (mem_inter.mp hv).1⟩
      · exact ⟨j2, (mem_inter.mp hv).1, (mem_inter.mp hu).1⟩
    obtain ⟨a, hpa, hpa1⟩ := hex_a
    obtain ⟨x, hx⟩ := hKhit k hk (a + 4)
    have hxK := (mem_inter.mp hx).1; have hxC4 := (mem_inter.mp hx).2
    have hxa : x ≠ p0 a := fun h => by have := (hp0_mem_c (a + 4) a).mp (h ▸ hxC4); revert this; fin_cases a <;> decide
    have hxa1 : x ≠ p0 (a + 1) := fun h => by have := (hp0_mem_c (a + 4) (a + 1)).mp (h ▸ hxC4); revert this; fin_cases a <;> decide
    have hpa_ne : p0 a ≠ p0 (a + 1) := fun h => by have := hp0_inj h; revert this; fin_cases a <;> decide
    have hxnP : x ∉ P0 := fun h => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      rcases (hp0_mem_c (a + 4) j).mp hxC4 with rfl | hj2
      · exact hK_no_adj_p k hk (a + 4) ⟨hxK, ((by decide : ∀ z : Fin 5, z + 4 + 2 = z + 1) a).symm ▸ hpa1⟩
      · have hj_eq : j = a + 2 := (by decide : ∀ x y : Fin 5, y + 2 = x + 4 → y = x + 2) a j hj2
        exact hK_no_adj_p k hk a ⟨hpa, hj_eq ▸ hxK⟩
    have hkeq : k = {p0 a, p0 (a + 1), x} := by
      refine (eq_of_subset_of_card_le (insert_subset hpa (insert_subset hpa1 (singleton_subset_iff.mpr hxK))) ?_).symm
      rw [card_insert_of_notMem (by simp [hpa_ne, hxa.symm]), card_pair hxa1.symm, hk3]
    exact ⟨a, hpa, hpa1, x, hxK, hxnP, hxC4, hkeq⟩
  have hK3_chords_adj : ∀ k1 ∈ K, ∀ k2 ∈ K, k1 ≠ k2 →
      ∀ a1 a2 : Fin 5, p0 a1 ∈ k1 → p0 (a1 + 1) ∈ k1 →
      (∃ x1 ∈ k1, x1 ∉ P0 ∧ x1 ∈ c (a1 + 4) ∧ k1 = {p0 a1, p0 (a1 + 1), x1}) →
      p0 a2 ∈ k2 → p0 (a2 + 1) ∈ k2 →
      (∃ x2 ∈ k2, x2 ∉ P0 ∧ x2 ∈ c (a2 + 4) ∧ k2 = {p0 a2, p0 (a2 + 1), x2}) →
      a2 = a1 + 1 ∨ a1 = a2 + 1 := by
    intro k1 hk1 k2 hk2 hne a1 a2 hp1a hp1b ⟨x1, _, hx1nP, hx1c, hk1eq⟩ hp2a hp2b ⟨x2, _, hx2nP, hx2c, hk2eq⟩
    have ha12 : a1 ≠ a2 := by
      intro heq; subst heq
      have hsub : ({p0 a1, p0 (a1 + 1)} : Block13) ⊆ k1 ∩ k2 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hp1a, hp2a⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hp1b, hp2b⟩
      have hne_p : p0 a1 ≠ p0 (a1 + 1) := fun h => by have := hp0_inj h; revert this; fin_cases a1 <;> decide
      have h2c : 2 ≤ (k1 ∩ k2).card := by have := card_le_card hsub; rw [card_pair hne_p] at this; exact this
      have h1c := hlin k1 (mem_filter.mp (hKL hk1)).1 k2 (mem_filter.mp (hKL hk2)).1 hne; omega
    obtain ⟨w, hw⟩ := hKint k1 hk1 k2 hk2 hne
    have hw1 : w ∈ k1 := (mem_inter.mp hw).1; have hw2 : w ∈ k2 := (mem_inter.mp hw).2
    rw [hk1eq] at hw1; rw [hk2eq] at hw2
    rcases mem_insert.mp hw1 with rfl | hw1'
    · rcases mem_insert.mp hw2 with h | hw2'
      · exact absurd (hp0_inj h) ha12
      · rcases mem_insert.mp hw2' with h | h
        · exact Or.inr (hp0_inj h)
        · exact absurd (mem_singleton.mp h ▸ mem_image.mpr ⟨a1, mem_univ _, rfl⟩) hx2nP
    · rcases mem_insert.mp hw1' with rfl | hw1''
      · rcases mem_insert.mp hw2 with h | hw2'
        · exact Or.inl (hp0_inj h).symm
        · rcases mem_insert.mp hw2' with h | h
          · have : a1 + 1 = a2 + 1 := hp0_inj h
            exact absurd ((by decide : ∀ x y : Fin 5, x + 1 = y + 1 → x = y) a1 a2 this) ha12
          · exact absurd (mem_singleton.mp h ▸ mem_image.mpr ⟨a1 + 1, mem_univ _, rfl⟩) hx2nP
      · rw [mem_singleton.mp hw1''] at hw2
        rcases mem_insert.mp hw2 with h | hw2'
        · exact absurd (h ▸ mem_image.mpr ⟨a2, mem_univ _, rfl⟩) hx1nP
        · rcases mem_insert.mp hw2' with h | h
          · exact absurd (h ▸ mem_image.mpr ⟨a2 + 1, mem_univ _, rfl⟩) hx1nP
          · have hx12 : x1 = x2 := mem_singleton.mp h
            have hc_eq := hv_uniq_c x1 hx1nP (a1 + 4) (a2 + 4) hx1c (hx12 ▸ hx2c)
            exact absurd ((by decide : ∀ x y : Fin 5, x + 4 = y + 4 → x = y) a1 a2 hc_eq) ha12
  let K3 := K.filter fun k => k.card = 3
  let K4 := K.filter fun k => k.card = 4
  have hK3_le2 : K3.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨k1, hk1, k2, hk2, h12⟩ := one_lt_card.mp (by omega : 1 < K3.card)
    have hpos3 : 0 < ((K3.erase k1).erase k2).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hk2⟩), card_erase_of_mem hk1]; omega
    obtain ⟨k3, hk3m⟩ := card_pos.mp hpos3
    have hk3 := mem_of_mem_erase (mem_of_mem_erase hk3m)
    have h31 := ne_of_mem_erase (mem_of_mem_erase hk3m)
    have h32 := ne_of_mem_erase hk3m
    obtain ⟨a1, ha11, ha12, h1ex⟩ := hK3_chord k1 (mem_filter.mp hk1).1 (mem_filter.mp hk1).2
    obtain ⟨a2, ha21, ha22, h2ex⟩ := hK3_chord k2 (mem_filter.mp hk2).1 (mem_filter.mp hk2).2
    obtain ⟨a3, ha31, ha32, h3ex⟩ := hK3_chord k3 (mem_filter.mp hk3).1 (mem_filter.mp hk3).2
    have h_12 := hK3_chords_adj k1 (mem_filter.mp hk1).1 k2 (mem_filter.mp hk2).1 h12 a1 a2 ha11 ha12 h1ex ha21 ha22 h2ex
    have h_13 := hK3_chords_adj k1 (mem_filter.mp hk1).1 k3 (mem_filter.mp hk3).1 h31.symm a1 a3 ha11 ha12 h1ex ha31 ha32 h3ex
    have h_23 := hK3_chords_adj k2 (mem_filter.mp hk2).1 k3 (mem_filter.mp hk3).1 h32.symm a2 a3 ha21 ha22 h2ex ha31 ha32 h3ex
    exact (by decide : ∀ x y z : Fin 5, (y = x + 1 ∨ x = y + 1) → (z = x + 1 ∨ x = z + 1) →
      (z = y + 1 ∨ y = z + 1) → False) a1 a2 a3 h_12 h_13 h_23
  have hK_part : K3.card + K4.card = 4 := by
    have hd : Disjoint K3 K4 := disjoint_left.mpr fun k h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu : K3 ∪ K4 = K := by
      ext k; simp only [K3, K4, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hk; have h1 := (mem_filter.mp (hKL hk)).2; have h2 := hb4 k (mem_filter.mp (hKL hk)).1
        rcases (by omega : k.card = 3 ∨ k.card = 4) with h | h <;> [exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, h⟩]
    have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hK4] at hc; exact hc
  let C4idx : Finset (Fin 5) := Finset.univ.filter fun i => (c i).card = 4
  have hC4_K4_le4 : C4idx.card + K4.card ≤ 4 := by
    have hdisj : Disjoint (C4idx.image c) K4 := disjoint_left.mpr fun b h1 h2 => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h1; exact hKdisjC (c i) (mem_filter.mp h2).1 i rfl
    have hsub : (C4idx.image c) ∪ K4 ⊆ L.filter fun b => b.card = 4 := by
      intro b hb; rcases mem_union.mp hb with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
        exact mem_filter.mpr ⟨(mem_filter.mp (hcL i)).1, (mem_filter.mp hi).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (hKL (mem_filter.mp h2).1)).1, (mem_filter.mp h2).2⟩
    have hle := (card_le_card hsub).trans hn4
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hcinj] at hle; exact hle
  have hC4_le2 : C4idx.card ≤ 2 := by omega
  -- Step 2: Rotate c by a : Fin 5 so that C4idx' ∈ {∅, {0}, {0,1}, {0,2}}!
  have hrot_exists : ∃ a : Fin 5,
      let S := Finset.univ.filter fun i : Fin 5 => (c (i + a)).card = 4
      S = ∅ ∨ S = {0} ∨ S = {0, 1} ∨ S = {0, 2} := by
    rcases (by omega : C4idx.card = 0 ∨ C4idx.card = 1 ∨ C4idx.card = 2) with h0 | h1 | h2
    · refine ⟨0, Or.inl ?_⟩
      ext i; simp only [mem_filter, mem_univ, true_and, add_zero, notMem_empty, iff_false]
      intro h; have : 0 < C4idx.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩; omega
    · obtain ⟨a, ha⟩ := card_eq_one.mp h1
      refine ⟨a, Or.inr (Or.inl ?_)⟩
      ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      have : i + a ∈ C4idx ↔ (c (i + a)).card = 4 := by simp [C4idx]
      rw [← this, ha, mem_singleton]
      exact ⟨fun h => by have := congrArg (· - a) h; simpa using this, fun h => by rw [h, zero_add]⟩
    · obtain ⟨u, v, huv, huv_eq⟩ := card_eq_two.mp h2
      have hcases : (v = u + 1 ∨ v = u + 2) ∨ (u = v + 1 ∨ u = v + 2) :=
        (by decide : ∀ x y : Fin 5, x ≠ y → (y = x + 1 ∨ y = x + 2) ∨ (x = y + 1 ∨ x = y + 2)) u v huv
      have hpair : ∀ (a d : Fin 5), C4idx = {a, a + d} →
          (Finset.univ.filter fun i : Fin 5 => (c (i + a)).card = 4) = {0, d} := by
        intro a d hEq
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        have : i + a ∈ C4idx ↔ (c (i + a)).card = 4 := by simp [C4idx]
        rw [← this, hEq, mem_insert, mem_singleton]
        constructor
        · rintro (h | h)
          · left; have := congrArg (· - a) h; simpa using this
          · right; have := congrArg (· - a) h; simpa [add_comm] using this
        · rintro (rfl | rfl)
          · left; simp
          · right; rw [add_comm]
      rcases hcases with (rfl | rfl) | (rfl | rfl)
      · exact ⟨u, Or.inr (Or.inr (Or.inl (hpair u 1 huv_eq)))⟩
      · exact ⟨u, Or.inr (Or.inr (Or.inr (hpair u 2 huv_eq)))⟩
      · exact ⟨v, Or.inr (Or.inr (Or.inl (hpair v 1 (by rw [huv_eq, pair_comm]))))⟩
      · exact ⟨v, Or.inr (Or.inr (Or.inr (hpair v 2 (by rw [huv_eq, pair_comm]))))⟩
  obtain ⟨rot, hrot_spec⟩ := hrot_exists
  let cr (i : Fin 5) : Block13 := c (i + rot)
  let p (i : Fin 5) : Fin 13 := p0 (i + rot)
  have hcr_L : ∀ i, cr i ∈ L.filter fun b => 3 ≤ b.card := fun i => hcL (i + rot)
  have hcr_inj : Function.Injective cr := fun i j h => by
    have := hcinj h; have := congrArg (· - rot) this; simpa using this
  have hcr_disj : ∀ i : Fin 5, Disjoint (cr i) (cr (i + 1)) := fun i => by
    have : i + 1 + rot = i + rot + 1 := add_right_comm i 1 rot
    dsimp only [cr]; rw [this]; exact hc_disj (i + rot)
  have hp_inj : Function.Injective p := fun i j h => by
    have := hp0_inj h; have := congrArg (· - rot) this; simpa using this
  have hp_mem : ∀ i j : Fin 5, p j ∈ cr i ↔ j = i ∨ j + 2 = i := fun i j => by
    dsimp only [p, cr]; rw [hp0_mem_c]
    constructor
    · rintro (h | h)
      · left; have := congrArg (· - rot) h; simpa using this
      · right; have := congrArg (· - rot) h; simpa [add_assoc, add_comm] using this
    · rintro (rfl | rfl)
      · left; rfl
      · right; exact (add_right_comm j 2 rot).symm
  have hKdisjCr : ∀ k ∈ K, ∀ i : Fin 5, k ≠ cr i := fun k hk i => hKdisjC k hk (i + rot)
  have hKhitCr : ∀ k ∈ K, ∀ i : Fin 5, (k ∩ cr i).Nonempty := fun k hk i => hKhit k hk (i + rot)
  -- Each cr i has 2 vertices in P = univ.image p (namely p i and p (i + 3)) and (cr i).card - 2 private vertices outside P!
  have hpriv_card : ∀ i : Fin 5, (cr i \ P0).card = (cr i).card - 2 := fun i => by
    have hP0_eq : cr i ∩ P0 = {p i, p (i + 3)} := by
      ext x; simp only [mem_inter, P0, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, ⟨j, rfl⟩⟩
        have hjm := (hp0_mem_c (i + rot) j).mp hx
        rcases hjm with rfl | hj2
        · left; rfl
        · right; dsimp only [p]; congr 1
          have : i + 3 + rot + 2 = i + rot := by
            have h5 : (3 : Fin 5) + 2 = 0 := by decide
            calc i + 3 + rot + 2 = i + rot + (3 + 2) := by abel
              _ = i + rot := by rw [h5, add_zero]
          have : j = i + 3 + rot := by
            have := congrArg (· - 2) (hj2.trans this.symm); simpa using this
          exact this
      · rintro (rfl | rfl)
        · exact ⟨(hp_mem i i).mpr (Or.inl rfl), ⟨i + rot, rfl⟩⟩
        · exact ⟨(hp_mem i (i + 3)).mpr (Or.inr (by fin_cases i <;> decide)), ⟨i + 3 + rot, rfl⟩⟩
    have hne : p i ≠ p (i + 3) := fun h => by have := hp_inj h; revert this; fin_cases i <;> decide
    have h2 : (cr i ∩ P0).card = 2 := by rw [hP0_eq, card_pair hne]
    have h1 := card_sdiff_add_card_inter (cr i) P0; omega
  have hpriv_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (cr i \ P0) (cr j \ P0) := fun i j hij =>
    disjoint_left.mpr fun x h1 h2 => by
      have heq := hv_uniq_c x (mem_sdiff.mp h1).2 (i + rot) (j + rot) (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
      exact hij (by have := congrArg (· - rot) heq; simpa using this)
  -- Helper to normalize a given (baseMasks, maxK4, allowSol) case after building σ : Fin 13 ≃ Fin 13!
  have hnorm_finish : ∀ (σ : Fin 13 ≃ Fin 13) (baseMasks : List ℕ) (maxK4 : ℕ) (allowSol : Bool),
      checkK4CliquesAux (candsC5 baseMasks) maxK4 allowSol = true →
      K4.card ≤ maxK4 →
      (∀ bm ∈ baseMasks, ∃ i : Fin 5, maskOf ((cr i).image σ.symm) = bm) →
      (allowSol = true → baseMasks = baseC5_1) →
      ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
        ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    intro σ baseMasks maxK4 allowSol hchk hK4le hbm_eq hallow_base
    let pull (b : Block13) : Block13 := b.image σ.symm
    let L' := L.image pull
    have hpull_inj : Function.Injective pull := fun a b h => by
      dsimp only [pull] at h
      ext x; constructor <;> intro hx
      · have : σ.symm x ∈ b.image σ.symm := h ▸ mem_image.mpr ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
      · have : σ.symm x ∈ a.image σ.symm := h.symm ▸ mem_image.mpr ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
    have hpull_card : ∀ b : Block13, (pull b).card = b.card := fun b => card_image_of_injective b σ.symm.injective
    have hpull_inter : ∀ a b : Block13, pull (a ∩ b) = pull a ∩ pull b := fun a b => image_inter a b σ.symm.injective
    have hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
      intro a ha b hb hne
      obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha; obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
      rw [← hpull_inter, hpull_card]; exact hlin a0 ha0 b0 hb0 (fun h => hne (congrArg pull h))
    have hK_cands : ∀ k ∈ K, (maskOf (pull k), decide ((pull k).card = 4)) ∈ candsC5 baseMasks := by
      intro k hk
      have h3 := (mem_filter.mp (hKL hk)).2; have h4 := hb4 k (mem_filter.mp (hKL hk)).1
      refine mem_candsC5 baseMasks (pull k) (by rw [hpull_card]; omega) fun bm hbm => ?_
      obtain ⟨i, hi⟩ := hbm_eq bm hbm
      rw [← hi]
      apply maskOf_bHit1
      rw [← hpull_inter, hpull_card]
      have h1 : 1 ≤ (k ∩ cr i).card := card_pos.mpr (hKhitCr k hk i)
      have h2 : (k ∩ cr i).card ≤ 1 := hlin k (mem_filter.mp (hKL hk)).1 (cr i) (mem_filter.mp (hcr_L i)).1 (hKdisjCr k hk i)
      omega
    -- Map the 4 blocks of K to 4 distinct indices in candsC5 baseMasks!
    let cands := candsC5 baseMasks
    have hex_idx : ∀ k ∈ K, ∃ idx : Fin cands.length, cands[idx.1] = (maskOf (pull k), decide ((pull k).card = 4)) := fun k hk => by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hK_cands k hk)
      exact ⟨⟨idx, hidx⟩, hget⟩
    -- Extract 4 distinct elements of K and sort their indices in cands!
    obtain ⟨k0, k1, k2, k3, h01, h02, h03, h12, h13, h23, hKeq⟩ := card_eq_four.mp hK4
    have hk0 : k0 ∈ K := hKeq ▸ by simp
    have hk1 : k1 ∈ K := hKeq ▸ by simp
    have hk2 : k2 ∈ K := hKeq ▸ by simp
    have hk3 : k3 ∈ K := hKeq ▸ by simp
    let IdxSet : Finset (Fin cands.length) :=
      {(hex_idx k0 hk0).choose, (hex_idx k1 hk1).choose, (hex_idx k2 hk2).choose, (hex_idx k3 hk3).choose}
    have hidx_ne : ∀ a (ha : a ∈ K) b (hb : b ∈ K), a ≠ b → (hex_idx a ha).choose ≠ (hex_idx b hb).choose := fun a ha b hb hab heq => by
      have h1 := (hex_idx a ha).choose_spec; have h2 := (hex_idx b hb).choose_spec
      rw [heq] at h1
      exact hab (hpull_inj (maskOf_inj (congrArg Prod.fst (h1.symm.trans h2))))
    have hIdx_card : IdxSet.card = 4 := by
      have hne01 := hidx_ne k0 hk0 k1 hk1 h01
      have hne02 := hidx_ne k0 hk0 k2 hk2 h02
      have hne03 := hidx_ne k0 hk0 k3 hk3 h03
      have hne12 := hidx_ne k1 hk1 k2 hk2 h12
      have hne13 := hidx_ne k1 hk1 k3 hk3 h13
      have hne23 := hidx_ne k2 hk2 k3 hk3 h23
      dsimp only [IdxSet]
      rw [card_insert_of_notMem (by simp [hne01, hne02, hne03]),
          card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
    have hIdx_len : (IdxSet.sort (· ≤ ·)).length = 4 := by rw [length_sort, hIdx_card]
    have hIdx_nd : (IdxSet.sort (· ≤ ·)).Pairwise (· < ·) := pairwise_lt_sort IdxSet
    match hs : IdxSet.sort (· ≤ ·) with
    | [i0, i1, i2, i3] =>
      rw [hs] at hIdx_nd
      have hi01 : i0.1 < i1.1 := List.pairwise_cons.mp hIdx_nd |>.1 i1 (by simp)
      have hi12 : i1.1 < i2.1 := List.pairwise_cons.mp (List.pairwise_cons.mp hIdx_nd).2 |>.1 i2 (by simp)
      have hi23 : i2.1 < i3.1 := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hIdx_nd).2).2 |>.1 i3 (by simp)
      have hkOf_spec : ∀ i ∈ IdxSet, ∃ k, ∃ (hk : k ∈ K), i = (hex_idx k hk).choose ∧
          cands[i.1] = (maskOf (pull k), decide ((pull k).card = 4)) := by
        intro i hi; simp only [IdxSet, mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨k0, hk0, rfl, (hex_idx k0 hk0).choose_spec⟩
        · exact ⟨k1, hk1, rfl, (hex_idx k1 hk1).choose_spec⟩
        · exact ⟨k2, hk2, rfl, (hex_idx k2 hk2).choose_spec⟩
        · exact ⟨k3, hk3, rfl, (hex_idx k3 hk3).choose_spec⟩
      have hi0S : i0 ∈ IdxSet := (mem_sort (· ≤ ·)).mp (hs ▸ by simp)
      have hi1S : i1 ∈ IdxSet := (mem_sort (· ≤ ·)).mp (hs ▸ by simp)
      have hi2S : i2 ∈ IdxSet := (mem_sort (· ≤ ·)).mp (hs ▸ by simp)
      have hi3S : i3 ∈ IdxSet := (mem_sort (· ≤ ·)).mp (hs ▸ by simp)
      obtain ⟨q0, hq0K, hq0i, hq0eq⟩ := hkOf_spec i0 hi0S
      obtain ⟨q1, hq1K, hq1i, hq1eq⟩ := hkOf_spec i1 hi1S
      obtain ⟨q2, hq2K, hq2i, hq2eq⟩ := hkOf_spec i2 hi2S
      obtain ⟨q3, hq3K, hq3i, hq3eq⟩ := hkOf_spec i3 hi3S
      have hq_ne : ∀ (a b : Block13) (ha : a ∈ K) (hb : b ∈ K) (ia ib : Fin cands.length),
          ia = (hex_idx a ha).choose → ib = (hex_idx b hb).choose → ia.1 < ib.1 → a ≠ b := by
        intro a b ha hb ia ib hia hib hlt heq; subst heq
        have : ia = ib := hia.trans hib.symm; rw [this] at hlt; omega
      have hq_hit : ∀ (a b : Block13) (ha : a ∈ K) (hb : b ∈ K) (ia ib : Fin cands.length),
          ia = (hex_idx a ha).choose → ib = (hex_idx b hb).choose → ia.1 < ib.1 →
          cands[ia.1] = (maskOf (pull a), decide ((pull a).card = 4)) →
          cands[ib.1] = (maskOf (pull b), decide ((pull b).card = 4)) →
          bHit1 cands[ia.1].1 cands[ib.1].1 = true := by
        intro a b ha hb ia ib hia hib hlt hae hbe
        have hne := hq_ne a b ha hb ia ib hia hib hlt
        rw [hae, hbe]; dsimp only
        apply maskOf_bHit1; rw [← hpull_inter, hpull_card]
        have h1 : 1 ≤ (a ∩ b).card := card_pos.mpr (hKint a ha b hb hne)
        have h2 : (a ∩ b).card ≤ 1 := hlin a (mem_filter.mp (hKL ha)).1 b (mem_filter.mp (hKL hb)).1 hne
        omega
      have hq01 := hq_ne q0 q1 hq0K hq1K i0 i1 hq0i hq1i hi01
      have hq02 := hq_ne q0 q2 hq0K hq2K i0 i2 hq0i hq2i (lt_trans hi01 hi12)
      have hq03 := hq_ne q0 q3 hq0K hq3K i0 i3 hq0i hq3i (lt_trans (lt_trans hi01 hi12) hi23)
      have hq12 := hq_ne q1 q2 hq1K hq2K i1 i2 hq1i hq2i hi12
      have hq13 := hq_ne q1 q3 hq1K hq3K i1 i3 hq1i hq3i (lt_trans hi12 hi23)
      have hq23 := hq_ne q2 q3 hq2K hq3K i2 i3 hq2i hq3i hi23
      have hq_set : ({q0, q1, q2, q3} : Finset Block13) = K := by
        refine eq_of_subset_of_card_le (insert_subset hq0K (insert_subset hq1K (insert_subset hq2K (singleton_subset_iff.mpr hq3K)))) ?_
        rw [card_insert_of_notMem (by simp [hq01, hq02, hq03]),
            card_insert_of_notMem (by simp [hq12, hq13]), card_pair hq23, hK4]
      have hn4_sum : (if cands[i0.1].2 then 1 else 0) + (if cands[i1.1].2 then 1 else 0) +
          (if cands[i2.1].2 then 1 else 0) + (if cands[i3.1].2 then 1 else 0) ≤ maxK4 := by
        rw [hq0eq, hq1eq, hq2eq, hq3eq]; dsimp only
        rw [hpull_card, hpull_card, hpull_card, hpull_card]
        have hK4_eq : K4.card = ∑ q ∈ K, if q.card = 4 then 1 else 0 := by
          dsimp only [K4]; rw [card_filter]
        rw [← hq_set, sum_insert (by simp [hq01, hq02, hq03]),
            sum_insert (by simp [hq12, hq13]), sum_pair hq23] at hK4_eq
        simp only [decide_eq_true_eq]
        omega
      have hres := checkK4CliquesAux_sound cands maxK4 allowSol hchk i0 i1 i2 i3 hi01 hi12 hi23
        (hq_hit q0 q1 hq0K hq1K i0 i1 hq0i hq1i hi01 hq0eq hq1eq)
        (hq_hit q0 q2 hq0K hq2K i0 i2 hq0i hq2i (lt_trans hi01 hi12) hq0eq hq2eq)
        (hq_hit q0 q3 hq0K hq3K i0 i3 hq0i hq3i (lt_trans (lt_trans hi01 hi12) hi23) hq0eq hq3eq)
        (hq_hit q1 q2 hq1K hq2K i1 i2 hq1i hq2i hi12 hq1eq hq2eq)
        (hq_hit q1 q3 hq1K hq3K i1 i3 hq1i hq3i (lt_trans hi12 hi23) hq1eq hq3eq)
        (hq_hit q2 q3 hq2K hq3K i2 i3 hq2i hq3i hi23 hq2eq hq3eq)
        hn4_sum
      have hbase1 : baseMasks = baseC5_1 := hallow_base hres.1
      rw [hq0eq, hq1eq, hq2eq, hq3eq] at hres; dsimp only at hres
      -- Build the 4 distinct masks Mq = {maskOf (pull q0), ..., maskOf (pull q3)}!
      let Mq : Finset ℕ := {maskOf (pull q0), maskOf (pull q1), maskOf (pull q2), maskOf (pull q3)}
      have hMq_card : Mq.card = 4 := by
        have hm01 : maskOf (pull q0) ≠ maskOf (pull q1) := fun h => hq01 (hpull_inj (maskOf_inj h))
        have hm02 : maskOf (pull q0) ≠ maskOf (pull q2) := fun h => hq02 (hpull_inj (maskOf_inj h))
        have hm03 : maskOf (pull q0) ≠ maskOf (pull q3) := fun h => hq03 (hpull_inj (maskOf_inj h))
        have hm12 : maskOf (pull q1) ≠ maskOf (pull q2) := fun h => hq12 (hpull_inj (maskOf_inj h))
        have hm13 : maskOf (pull q1) ≠ maskOf (pull q3) := fun h => hq13 (hpull_inj (maskOf_inj h))
        have hm23 : maskOf (pull q2) ≠ maskOf (pull q3) := fun h => hq23 (hpull_inj (maskOf_inj h))
        dsimp only [Mq]
        rw [card_insert_of_notMem (by simp [hm01, hm02, hm03]),
            card_insert_of_notMem (by simp [hm12, hm13]), card_pair hm23]
      have hMq_mem : ∀ m ∈ Mq, ∃ B ∈ L'.filter fun b => 3 ≤ b.card, maskOf B = m := by
        intro m hm; simp only [Mq, mem_insert, mem_singleton] at hm
        have hmk : ∀ q ∈ K, pull q ∈ L'.filter fun b => 3 ≤ b.card := fun q hq =>
          mem_filter.mpr ⟨mem_image.mpr ⟨q, (mem_filter.mp (hKL hq)).1, rfl⟩,
            by rw [hpull_card]; exact (mem_filter.mp (hKL hq)).2⟩
        rcases hm with rfl | rfl | rfl | rfl
        · exact ⟨pull q0, hmk q0 hq0K, rfl⟩
        · exact ⟨pull q1, hmk q1 hq1K, rfl⟩
        · exact ⟨pull q2, hmk q2 hq2K, rfl⟩
        · exact ⟨pull q3, hmk q3 hq3K, rfl⟩
      have hL'3_le13 : (L'.filter fun b => 3 ≤ b.card).card ≤ 13 := by
        have heq : L'.filter (fun b => 3 ≤ b.card) = (L.filter fun b => 3 ≤ b.card).image pull := by
          ext b; simp only [L', mem_filter, mem_image]
          constructor
          · rintro ⟨⟨a, haL, rfl⟩, h3⟩; exact ⟨a, ⟨haL, by rwa [hpull_card] at h3⟩, rfl⟩
          · rintro ⟨a, ⟨haL, h3⟩, rfl⟩; exact ⟨⟨a, haL, rfl⟩, by rwa [hpull_card]⟩
        rw [heq, card_image_of_injective _ hpull_inj]; exact hL3_le13
      have hb4' : ∀ b ∈ L', b.card ≤ 4 := by
        intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; rw [hpull_card]; exact hb4 a ha
      have hn4' : (L'.filter fun b => b.card = 4).card ≤ 4 := by
        have heq : L'.filter (fun b => b.card = 4) = (L.filter fun b => b.card = 4).image pull := by
          ext b; simp only [L', mem_filter, mem_image]
          constructor
          · rintro ⟨⟨a, haL, rfl⟩, h4⟩; exact ⟨a, ⟨haL, by rwa [hpull_card] at h4⟩, rfl⟩
          · rintro ⟨a, ⟨haL, h4⟩, rfl⟩; exact ⟨⟨a, haL, rfl⟩, by rwa [hpull_card]⟩
        rw [heq, card_image_of_injective _ hpull_inj]; exact hn4
      have hbaseC5_1_mem : ∀ bm ∈ baseC5_1, ∃ B ∈ L'.filter fun b => 3 ≤ b.card, maskOf B = bm := by
        intro bm hbm
        obtain ⟨i, hi⟩ := hbm_eq bm (hbase1 ▸ hbm)
        exact ⟨pull (cr i), mem_filter.mpr ⟨mem_image.mpr ⟨cr i, (mem_filter.mp (hcr_L i)).1, rfl⟩,
          by rw [hpull_card]; exact (mem_filter.mp (hcr_L i)).2⟩, hi⟩
      rcases hres.2 with hA | hB
      · -- Case solA: Mq = solA.toFinset!
        have hMq_eq : Mq = solA.toFinset := by
          refine eq_of_subset_of_card_le ?_ (by rw [hMq_card]; decide)
          intro m hm; rw [List.mem_toFinset]
          simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hA
          simp only [Mq, mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact hA _ (Or.inl rfl)
          · exact hA _ (Or.inr (Or.inl rfl))
          · exact hA _ (Or.inr (Or.inr (Or.inl rfl)))
          · exact hA _ (Or.inr (Or.inr (Or.inr rfl)))
        apply transport_7col (L.filter fun b => 3 ≤ b.card) (L'.filter fun b => 3 ≤ b.card) σ
          (fun b hb => mem_filter.mpr ⟨mem_image.mpr ⟨b, (mem_filter.mp hb).1, rfl⟩,
            by rw [hpull_card]; exact (mem_filter.mp hb).2⟩)
        refine canon_base_7col L' hlin' hL'3_le13 hb4' hn4' ?_
        intro bm hbm
        have hsplit : bm ∈ baseC5_1 ∨ bm ∈ solA := by
          have : canonBaseMasks = baseC5_1 ++ solA := by decide
          rw [this, List.mem_append] at hbm; exact hbm
        rcases hsplit with h1 | h2
        · exact hbaseC5_1_mem bm h1
        · exact hMq_mem bm (hMq_eq ▸ List.mem_toFinset.mpr h2)
      · -- Case solB: apply swap(5, 10) to L'!
        have hMq_eq : Mq = solB.toFinset := by
          refine eq_of_subset_of_card_le ?_ (by rw [hMq_card]; decide)
          intro m hm; rw [List.mem_toFinset]
          simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hB
          simp only [Mq, mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact hB _ (Or.inl rfl)
          · exact hB _ (Or.inr (Or.inl rfl))
          · exact hB _ (Or.inr (Or.inr (Or.inl rfl)))
          · exact hB _ (Or.inr (Or.inr (Or.inr rfl)))
        let τ : Fin 13 ≃ Fin 13 := Equiv.swap (5 : Fin 13) 10
        let pull2 (b : Block13) : Block13 := b.image τ.symm
        let L'' := L'.image pull2
        have hpull2_inj : Function.Injective pull2 := fun a b h => by
          dsimp only [pull2] at h
          ext x; constructor <;> intro hx
          · have : τ.symm x ∈ b.image τ.symm := h ▸ mem_image.mpr ⟨x, hx, rfl⟩
            obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [τ.symm.injective hyx] at hy
          · have : τ.symm x ∈ a.image τ.symm := h.symm ▸ mem_image.mpr ⟨x, hx, rfl⟩
            obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [τ.symm.injective hyx] at hy
        have hpull2_card : ∀ b : Block13, (pull2 b).card = b.card := fun b => card_image_of_injective b τ.symm.injective
        have hlin'' : ∀ a ∈ L'', ∀ b ∈ L'', a ≠ b → (a ∩ b).card ≤ 1 := by
          intro a ha b hb hne
          obtain ⟨a0, ha0, rfl⟩ := mem_image.mp ha; obtain ⟨b0, hb0, rfl⟩ := mem_image.mp hb
          rw [← image_inter _ _ τ.symm.injective, hpull2_card]; exact hlin' a0 ha0 b0 hb0 (fun h => hne (congrArg pull2 h))
        have hL''3_le13 : (L''.filter fun b => 3 ≤ b.card).card ≤ 13 := by
          have heq : L''.filter (fun b => 3 ≤ b.card) = (L'.filter fun b => 3 ≤ b.card).image pull2 := by
            ext b; simp only [L'', mem_filter, mem_image]
            constructor
            · rintro ⟨⟨a, haL, rfl⟩, h3⟩; exact ⟨a, ⟨haL, by rwa [hpull2_card] at h3⟩, rfl⟩
            · rintro ⟨a, ⟨haL, h3⟩, rfl⟩; exact ⟨⟨a, haL, rfl⟩, by rwa [hpull2_card]⟩
          rw [heq, card_image_of_injective _ hpull2_inj]; exact hL'3_le13
        have hb4'' : ∀ b ∈ L'', b.card ≤ 4 := by
          intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; rw [hpull2_card]; exact hb4' a ha
        have hn4'' : (L''.filter fun b => b.card = 4).card ≤ 4 := by
          have heq : L''.filter (fun b => b.card = 4) = (L'.filter fun b => b.card = 4).image pull2 := by
            ext b; simp only [L'', mem_filter, mem_image]
            constructor
            · rintro ⟨⟨a, haL, rfl⟩, h4⟩; exact ⟨a, ⟨haL, by rwa [hpull2_card] at h4⟩, rfl⟩
            · rintro ⟨a, ⟨haL, h4⟩, rfl⟩; exact ⟨⟨a, haL, rfl⟩, by rwa [hpull2_card]⟩
          rw [heq, card_image_of_injective _ hpull2_inj]; exact hn4'
        have hswap_step : ∀ (B0 B1 : Block13), maskOf B0 ∈ baseC5_1 ++ solB → B1 = pull2 B0 →
            ∃ B ∈ L''.filter fun b => 3 ≤ b.card, maskOf B = maskOf B1 := by
          intro B0 B1 hB0 rfl
          have hexB0 : ∃ B ∈ L'.filter fun b => 3 ≤ b.card, maskOf B = maskOf B0 := by
            rw [List.mem_append] at hB0
            rcases hB0 with h1 | h2
            · exact hbaseC5_1_mem _ h1
            · exact hMq_mem _ (hMq_eq ▸ List.mem_toFinset.mpr h2)
          obtain ⟨B, hBL', hBm⟩ := hexB0
          have hBeq : B = B0 := maskOf_inj hBm
          subst hBeq
          exact ⟨pull2 B, mem_filter.mpr ⟨mem_image.mpr ⟨B, (mem_filter.mp hBL').1, rfl⟩,
            by rw [hpull2_card]; exact (mem_filter.mp hBL').2⟩, rfl⟩
        have hτ : ∀ x : Fin 13, τ.symm x = if x = 5 then 10 else if x = 10 then 5 else x := fun x => by
          dsimp only [τ]; rw [Equiv.symm_swap]; fin_cases x <;> decide
        have hswap3 : ∀ (a b c : Fin 13), mk3 a.1 b.1 c.1 ∈ baseC5_1 ++ solB →
            ∃ B ∈ L''.filter fun x => 3 ≤ x.card, maskOf B = mk3 (τ.symm a).1 (τ.symm b).1 (τ.symm c).1 := fun a b c hm => by
          obtain ⟨B, hB, hBm⟩ := hswap_step {a, b, c} (pull2 {a, b, c}) (by rw [maskOf_mk3]; exact hm) rfl
          refine ⟨B, hB, hBm.trans ?_⟩
          simp only [pull2, image_insert, image_singleton]; rw [maskOf_mk3]
        have hswap4 : ∀ (a b c d : Fin 13), mk4 a.1 b.1 c.1 d.1 ∈ baseC5_1 ++ solB →
            ∃ B ∈ L''.filter fun x => 3 ≤ x.card, maskOf B = mk4 (τ.symm a).1 (τ.symm b).1 (τ.symm c).1 (τ.symm d).1 := fun a b c d hm => by
          obtain ⟨B, hB, hBm⟩ := hswap_step {a, b, c, d} (pull2 {a, b, c, d}) (by rw [maskOf_mk4]; exact hm) rfl
          refine ⟨B, hB, hBm.trans ?_⟩
          simp only [pull2, image_insert, image_singleton]; rw [maskOf_mk4]
        apply transport_7col (L.filter fun b => 3 ≤ b.card) (L'.filter fun b => 3 ≤ b.card) σ
          (fun b hb => mem_filter.mpr ⟨mem_image.mpr ⟨b, (mem_filter.mp hb).1, rfl⟩,
            by rw [hpull_card]; exact (mem_filter.mp hb).2⟩)
        apply transport_7col (L'.filter fun b => 3 ≤ b.card) (L''.filter fun b => 3 ≤ b.card) τ
          (fun b hb => mem_filter.mpr ⟨mem_image.mpr ⟨b, (mem_filter.mp hb).1, rfl⟩,
            by rw [hpull2_card]; exact (mem_filter.mp hb).2⟩)
        refine canon_base_7col L'' hlin'' hL''3_le13 hb4'' hn4'' ?_
        intro bm hbm
        have hcases : bm = mk4 0 3 5 10 ∨ bm = mk3 1 4 6 ∨ bm = mk3 0 2 7 ∨ bm = mk3 1 3 8 ∨ bm = mk3 2 4 9 ∨
            bm = mk3 1 2 5 ∨ bm = mk4 1 7 9 10 ∨ bm = mk4 2 6 8 10 ∨ bm = mk4 4 5 7 8 := by
          unfold canonBaseMasks canonBase at hbm; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hbm
          exact hbm
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨B, hB, hBm⟩ := hswap4 0 3 5 10 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap3 1 4 6 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap3 0 2 7 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap3 1 3 8 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap3 2 4 9 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap3 1 2 10 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap4 1 5 7 9 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap4 2 5 6 8 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
        · obtain ⟨B, hB, hBm⟩ := hswap4 4 7 8 10 (by decide)
          exact ⟨B, hB, hBm.trans (by simp only [hτ]; decide)⟩
    | [] => rw [hs] at hIdx_len; simp at hIdx_len
    | [_] => rw [hs] at hIdx_len; simp at hIdx_len
    | [_, _] => rw [hs] at hIdx_len; simp at hIdx_len
    | [_, _, _] => rw [hs] at hIdx_len; simp at hIdx_len
    | _ :: _ :: _ :: _ :: _ :: _ => rw [hs] at hIdx_len; simp at hIdx_len
  -- Step 3: Pick 1 private vertex q i ∈ cr i \ P0 for each i : Fin 5!
  have hpriv_pos : ∀ i : Fin 5, (cr i \ P0).Nonempty := fun i => card_pos.mp (by
    have h3 := (mem_filter.mp (hcr_L i)).2; have := hpriv_card i; omega)
  let q (i : Fin 5) : Fin 13 := (hpriv_pos i).choose
  have hq_mem : ∀ i : Fin 5, q i ∈ cr i \ P0 := fun i => (hpriv_pos i).choose_spec
  have hq_inj : Function.Injective q := fun i j h => by
    by_contra hij; exact disjoint_left.mp (hpriv_disj i j hij) (hq_mem i) (h ▸ hq_mem j)
  have hq_ne_p : ∀ i j : Fin 5, q i ≠ p j := fun i j h =>
    (mem_sdiff.mp (hq_mem i)).2 (h ▸ mem_image.mpr ⟨j + rot, mem_univ _, rfl⟩)
  -- Helper: if (cr i).card = 3 then cr i = {p i, p (i + 3), q i}
  have hcr_eq3 : ∀ i : Fin 5, (cr i).card = 3 → cr i = {p i, p (i + 3), q i} := fun i h3 => by
    have h1 : p i ∈ cr i := (hp_mem i i).mpr (Or.inl rfl)
    have h2 : p (i + 3) ∈ cr i := (hp_mem i (i + 3)).mpr (Or.inr (by fin_cases i <;> decide))
    have hq1 : q i ∈ cr i := (mem_sdiff.mp (hq_mem i)).1
    have hne12 : p i ≠ p (i + 3) := fun h => by have := hp_inj h; revert this; fin_cases i <;> decide
    have hne1q : p i ≠ q i := (hq_ne_p i i).symm
    have hne2q : p (i + 3) ≠ q i := (hq_ne_p i (i + 3)).symm
    refine (eq_of_subset_of_card_le (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr hq1))) ?_).symm
    rw [card_insert_of_notMem (by simp [hne12, hne1q]), card_pair hne2q, h3]
  -- Helper: if (cr i).card = 4 then ∃ r ∈ (cr i \ P0).erase (q i), cr i = {p i, p (i + 3), q i, r}
  have hcr_eq4 : ∀ i : Fin 5, (cr i).card = 4 → ∃ r ∈ (cr i \ P0).erase (q i), cr i = {p i, p (i + 3), q i, r} := fun i h4 => by
    have hpc := hpriv_card i
    have hpos : 0 < ((cr i \ P0).erase (q i)).card := by rw [card_erase_of_mem (hq_mem i)]; omega
    obtain ⟨r, hr⟩ := card_pos.mp hpos
    have hrm := mem_of_mem_erase hr; have hrne := ne_of_mem_erase hr
    have h1 : p i ∈ cr i := (hp_mem i i).mpr (Or.inl rfl)
    have h2 : p (i + 3) ∈ cr i := (hp_mem i (i + 3)).mpr (Or.inr (by fin_cases i <;> decide))
    have hq1 : q i ∈ cr i := (mem_sdiff.mp (hq_mem i)).1
    have hr1 : r ∈ cr i := (mem_sdiff.mp hrm).1
    have hne12 : p i ≠ p (i + 3) := fun h => by have := hp_inj h; revert this; fin_cases i <;> decide
    have hne1q : p i ≠ q i := (hq_ne_p i i).symm
    have hne2q : p (i + 3) ≠ q i := (hq_ne_p i (i + 3)).symm
    have hne1r : p i ≠ r := fun h => (mem_sdiff.mp hrm).2 (h ▸ mem_image.mpr ⟨i + rot, mem_univ _, rfl⟩)
    have hne2r : p (i + 3) ≠ r := fun h => (mem_sdiff.mp hrm).2 (h ▸ mem_image.mpr ⟨i + 3 + rot, mem_univ _, rfl⟩)
    refine ⟨r, hr, (eq_of_subset_of_card_le (insert_subset h1 (insert_subset h2 (insert_subset hq1 (singleton_subset_iff.mpr hr1)))) ?_).symm⟩
    rw [card_insert_of_notMem (by simp [hne12, hne1q, hne1r]),
        card_insert_of_notMem (by simp [hne2q, hne2r]), card_pair hrne.symm, h4]
  have hcr_card3_of_not4 : ∀ i : Fin 5, (cr i).card ≠ 4 → (cr i).card = 3 := fun i hne => by
    have h3 := (mem_filter.mp (hcr_L i)).2; have h4 := hb4 (cr i) (mem_filter.mp (hcr_L i)).1; omega
  have hC4rot_card : (Finset.univ.filter fun i : Fin 5 => (cr i).card = 4).card = C4idx.card := by
    have hbij : (Finset.univ.filter fun i : Fin 5 => (cr i).card = 4).image (· + rot) = C4idx := by
      ext j; simp only [C4idx, cr, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hij⟩ => hij ▸ hi, fun hj => ⟨j - rot, by simpa using hj, sub_add_cancel j rot⟩⟩
    have hinj : Function.Injective (fun i : Fin 5 => i + rot) := fun a b h => by
      have := congrArg (· - rot) h; simpa using this
    rw [← hbij, card_image_of_injective _ hinj]
  -- Dispatch the 4 cases of hrot_spec!
  rcases hrot_spec with hS0 | hS1 | hS2 | hS3
  · -- Case 0: S = ∅ (all 5 cr i are 3-blocks!)
    have hall3 : ∀ i : Fin 5, (cr i).card = 3 := fun i => hcr_card3_of_not4 i fun h4 => by
      have : i ∈ (∅ : Finset (Fin 5)) := hS0 ▸ mem_filter.mpr ⟨mem_univ i, h4⟩; simp at this
    let v : Fin 10 → Fin 13 := fun j => if h : j.1 < 5 then p ⟨j.1, h⟩ else q ⟨j.1 - 5, by omega⟩
    have hv_inj : Function.Injective v := by
      intro a b h; apply Fin.ext; dsimp only [v] at h
      by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5 <;> simp only [ha, hb, ↓reduceDIte] at h
      · exact congrArg (fun z : Fin 5 => z.1) (hp_inj h)
      · exact absurd h.symm (hq_ne_p _ _)
      · exact absurd h (hq_ne_p _ _)
      · have hq := congrArg (fun z : Fin 5 => z.1) (hq_inj h); dsimp only at hq; omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_inj (by omega : 10 ≤ 13) v hv_inj
    have hσp : ∀ i : Fin 5, σ.symm (p i) = ⟨i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨i.1, by omega⟩; simpa [v, i.2] using this.symm
    have hσq : ∀ i : Fin 5, σ.symm (q i) = ⟨5 + i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨5 + i.1, by omega⟩
      have hnot : ¬ (5 + i.1 < 5) := by omega
      have hsub : 5 + i.1 - 5 = i.1 := by omega
      simpa [v, hnot, hsub] using this.symm
    refine hnorm_finish σ baseC5_0 4 false c5_case0_ok (by omega) ?_ (by decide)
    intro bm hbm
    simp only [baseC5_0, List.mem_cons, List.not_mem_nil, or_false] at hbm
    rcases hbm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [hcr_eq3 0 (hall3 0)]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨1, by rw [hcr_eq3 1 (hall3 1)]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨2, by rw [hcr_eq3 2 (hall3 2)]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨3, by rw [hcr_eq3 3 (hall3 3)]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨4, by rw [hcr_eq3 4 (hall3 4)]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
  · -- Case 1: S = {0} (cr 0 is 4-block, cr 1..4 are 3-blocks!)
    have hC4_1 : C4idx.card = 1 := by rw [← hC4rot_card, hS1, card_singleton]
    have h04 : (cr 0).card = 4 := by
      have hm : (0 : Fin 5) ∈ Finset.univ.filter fun i : Fin 5 => (c (i + rot)).card = 4 := hS1.symm ▸ mem_singleton_self 0
      exact (mem_filter.mp hm).2
    have h3_of_ne0 : ∀ i : Fin 5, i ≠ 0 → (cr i).card = 3 := fun i hi => hcr_card3_of_not4 i fun h4 => by
      have : i ∈ ({0} : Finset (Fin 5)) := hS1 ▸ mem_filter.mpr ⟨mem_univ i, h4⟩
      exact hi (mem_singleton.mp this)
    obtain ⟨r0, hr0m, hcr0_eq⟩ := hcr_eq4 0 h04
    have hr0_priv : r0 ∈ cr 0 \ P0 := mem_of_mem_erase hr0m
    have hr0_ne_q0 : r0 ≠ q 0 := ne_of_mem_erase hr0m
    have hr0_ne_p : ∀ j : Fin 5, r0 ≠ p j := fun j h => (mem_sdiff.mp hr0_priv).2 (h ▸ mem_image.mpr ⟨j + rot, mem_univ _, rfl⟩)
    have hr0_ne_q : ∀ j : Fin 5, r0 ≠ q j := fun j h => by
      by_cases hj0 : j = 0
      · exact hr0_ne_q0 (hj0 ▸ h)
      · exact disjoint_left.mp (hpriv_disj 0 j (Ne.symm hj0)) hr0_priv (h ▸ hq_mem j)
    let v : Fin 11 → Fin 13 := fun j =>
      if h : j.1 < 5 then p ⟨j.1, h⟩ else if h2 : j.1 < 10 then q ⟨j.1 - 5, by omega⟩ else r0
    have hv_inj : Function.Injective v := by
      intro a b h; apply Fin.ext; dsimp only [v] at h
      by_cases ha1 : a.1 < 5 <;> by_cases hb1 : b.1 < 5 <;> simp only [ha1, hb1, ↓reduceDIte] at h
      · exact congrArg (fun z : Fin 5 => z.1) (hp_inj h)
      · by_cases hb2 : b.1 < 10 <;> simp only [hb2, ↓reduceDIte] at h
        · exact absurd h.symm (hq_ne_p _ _)
        · exact absurd h.symm (hr0_ne_p _)
      · by_cases ha2 : a.1 < 10 <;> simp only [ha2, ↓reduceDIte] at h
        · exact absurd h (hq_ne_p _ _)
        · exact absurd h (hr0_ne_p _)
      · by_cases ha2 : a.1 < 10 <;> by_cases hb2 : b.1 < 10 <;> simp only [ha2, hb2, ↓reduceDIte] at h
        · have hq := congrArg (fun z : Fin 5 => z.1) (hq_inj h); dsimp only at hq; omega
        · exact absurd h.symm (hr0_ne_q _)
        · exact absurd h (hr0_ne_q _)
        · omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_inj (by omega : 11 ≤ 13) v hv_inj
    have hσp : ∀ i : Fin 5, σ.symm (p i) = ⟨i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨i.1, by omega⟩; simpa [v, i.2] using this.symm
    have hσq : ∀ i : Fin 5, σ.symm (q i) = ⟨5 + i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨5 + i.1, by omega⟩
      have h1 : ¬ (5 + i.1 < 5) := by omega
      have h2 : 5 + i.1 < 10 := by omega
      have hsub : 5 + i.1 - 5 = i.1 := by omega
      simpa [v, h1, h2, hsub] using this.symm
    have hσr0 : σ.symm r0 = 10 := by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨10, by omega⟩; simpa [v] using this.symm
    refine hnorm_finish σ baseC5_1 3 true c5_case1_ok (by omega) ?_ (fun _ => rfl)
    intro bm hbm
    simp only [baseC5_1, List.mem_cons, List.not_mem_nil, or_false] at hbm
    rcases hbm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [hcr0_eq]; simp only [image_insert, image_singleton, hσp, hσq, hσr0]; rw [maskOf_mk4]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨1, by rw [hcr_eq3 1 (h3_of_ne0 1 (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨2, by rw [hcr_eq3 2 (h3_of_ne0 2 (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨3, by rw [hcr_eq3 3 (h3_of_ne0 3 (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨4, by rw [hcr_eq3 4 (h3_of_ne0 4 (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
  · -- Case 2: S = {0, 1}
    have hC4_2 : C4idx.card = 2 := by rw [← hC4rot_card, hS2, card_pair (by decide)]
    have h04 : (cr 0).card = 4 := by
      have hm : (0 : Fin 5) ∈ Finset.univ.filter fun i : Fin 5 => (c (i + rot)).card = 4 := hS2.symm ▸ mem_insert_self 0 {1}
      exact (mem_filter.mp hm).2
    have h14 : (cr 1).card = 4 := by
      have hm : (1 : Fin 5) ∈ Finset.univ.filter fun i : Fin 5 => (c (i + rot)).card = 4 := hS2.symm ▸ mem_insert_of_mem (mem_singleton_self 1)
      exact (mem_filter.mp hm).2
    have h3_other : ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → (cr i).card = 3 := fun i h0 h1 => hcr_card3_of_not4 i fun h4 => by
      have : i ∈ ({0, 1} : Finset (Fin 5)) := hS2 ▸ mem_filter.mpr ⟨mem_univ i, h4⟩
      simp [h0, h1] at this
    obtain ⟨r0, hr0m, hcr0_eq⟩ := hcr_eq4 0 h04
    obtain ⟨r1, hr1m, hcr1_eq⟩ := hcr_eq4 1 h14
    have hr0_priv : r0 ∈ cr 0 \ P0 := mem_of_mem_erase hr0m
    have hr1_priv : r1 ∈ cr 1 \ P0 := mem_of_mem_erase hr1m
    have hr0_ne_p : ∀ j : Fin 5, r0 ≠ p j := fun j h => (mem_sdiff.mp hr0_priv).2 (h ▸ mem_image.mpr ⟨j + rot, mem_univ _, rfl⟩)
    have hr1_ne_p : ∀ j : Fin 5, r1 ≠ p j := fun j h => (mem_sdiff.mp hr1_priv).2 (h ▸ mem_image.mpr ⟨j + rot, mem_univ _, rfl⟩)
    have hr0_ne_q : ∀ j : Fin 5, r0 ≠ q j := fun j h => by
      by_cases hj : j = 0
      · exact ne_of_mem_erase hr0m (hj ▸ h)
      · exact disjoint_left.mp (hpriv_disj 0 j (Ne.symm hj)) hr0_priv (h ▸ hq_mem j)
    have hr1_ne_q : ∀ j : Fin 5, r1 ≠ q j := fun j h => by
      by_cases hj : j = 1
      · exact ne_of_mem_erase hr1m (hj ▸ h)
      · exact disjoint_left.mp (hpriv_disj 1 j (Ne.symm hj)) hr1_priv (h ▸ hq_mem j)
    have hr01 : r0 ≠ r1 := fun h => disjoint_left.mp (hpriv_disj 0 1 (by decide)) hr0_priv (h ▸ hr1_priv)
    let v : Fin 12 → Fin 13 := fun j =>
      if h : j.1 < 5 then p ⟨j.1, h⟩
      else if h2 : j.1 < 10 then q ⟨j.1 - 5, by omega⟩
      else if j.1 = 10 then r0 else r1
    have hv_inj : Function.Injective v := by
      intro a b h; apply Fin.ext; dsimp only [v] at h
      by_cases ha1 : a.1 < 5 <;> by_cases hb1 : b.1 < 5 <;> simp only [ha1, hb1, ↓reduceDIte] at h
      · exact congrArg (fun z : Fin 5 => z.1) (hp_inj h)
      · by_cases hb2 : b.1 < 10 <;> simp only [hb2, ↓reduceDIte] at h
        · exact absurd h.symm (hq_ne_p _ _)
        · by_cases hb3 : b.1 = 10 <;> simp only [hb3, ↓reduceIte] at h
          · exact absurd h.symm (hr0_ne_p _)
          · exact absurd h.symm (hr1_ne_p _)
      · by_cases ha2 : a.1 < 10 <;> simp only [ha2, ↓reduceDIte] at h
        · exact absurd h (hq_ne_p _ _)
        · by_cases ha3 : a.1 = 10 <;> simp only [ha3, ↓reduceIte] at h
          · exact absurd h (hr0_ne_p _)
          · exact absurd h (hr1_ne_p _)
      · by_cases ha2 : a.1 < 10 <;> by_cases hb2 : b.1 < 10 <;> simp only [ha2, hb2, ↓reduceDIte] at h
        · have hq := congrArg (fun z : Fin 5 => z.1) (hq_inj h); dsimp only at hq; omega
        · by_cases hb3 : b.1 = 10 <;> simp only [hb3, ↓reduceIte] at h
          · exact absurd h.symm (hr0_ne_q _)
          · exact absurd h.symm (hr1_ne_q _)
        · by_cases ha3 : a.1 = 10 <;> simp only [ha3, ↓reduceIte] at h
          · exact absurd h (hr0_ne_q _)
          · exact absurd h (hr1_ne_q _)
        · by_cases ha3 : a.1 = 10 <;> by_cases hb3 : b.1 = 10 <;> simp only [ha3, hb3, ↓reduceIte] at h
          · omega
          · exact absurd h hr01
          · exact absurd h.symm hr01
          · omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_inj (by omega : 12 ≤ 13) v hv_inj
    have hσp : ∀ i : Fin 5, σ.symm (p i) = ⟨i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨i.1, by omega⟩; simpa [v, i.2] using this.symm
    have hσq : ∀ i : Fin 5, σ.symm (q i) = ⟨5 + i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨5 + i.1, by omega⟩
      have h1 : ¬ (5 + i.1 < 5) := by omega
      have h2 : 5 + i.1 < 10 := by omega
      have hsub : 5 + i.1 - 5 = i.1 := by omega
      simpa [v, h1, h2, hsub] using this.symm
    have hσr0 : σ.symm r0 = 10 := by
      apply σ.injective; rw [σ.apply_symm_apply]; have := hσ ⟨10, by omega⟩; simpa [v] using this.symm
    have hσr1 : σ.symm r1 = 11 := by
      apply σ.injective; rw [σ.apply_symm_apply]; have := hσ ⟨11, by omega⟩; simpa [v] using this.symm
    refine hnorm_finish σ baseC5_2 2 false c5_case2_ok (by omega) ?_ (by decide)
    intro bm hbm
    simp only [baseC5_2, List.mem_cons, List.not_mem_nil, or_false] at hbm
    rcases hbm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [hcr0_eq]; simp only [image_insert, image_singleton, hσp, hσq, hσr0]; rw [maskOf_mk4]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨1, by rw [hcr1_eq]; simp only [image_insert, image_singleton, hσp, hσq, hσr1]; rw [maskOf_mk4]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨2, by rw [hcr_eq3 2 (h3_other 2 (by decide) (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨3, by rw [hcr_eq3 3 (h3_other 3 (by decide) (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨4, by rw [hcr_eq3 4 (h3_other 4 (by decide) (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
  · -- Case 3: S = {0, 2}
    have hC4_2 : C4idx.card = 2 := by rw [← hC4rot_card, hS3, card_pair (by decide)]
    have h04 : (cr 0).card = 4 := by
      have hm : (0 : Fin 5) ∈ Finset.univ.filter fun i : Fin 5 => (c (i + rot)).card = 4 := hS3.symm ▸ mem_insert_self 0 {2}
      exact (mem_filter.mp hm).2
    have h24 : (cr 2).card = 4 := by
      have hm : (2 : Fin 5) ∈ Finset.univ.filter fun i : Fin 5 => (c (i + rot)).card = 4 := hS3.symm ▸ mem_insert_of_mem (mem_singleton_self 2)
      exact (mem_filter.mp hm).2
    have h3_other : ∀ i : Fin 5, i ≠ 0 → i ≠ 2 → (cr i).card = 3 := fun i h0 h2 => hcr_card3_of_not4 i fun h4 => by
      have : i ∈ ({0, 2} : Finset (Fin 5)) := hS3 ▸ mem_filter.mpr ⟨mem_univ i, h4⟩
      simp [h0, h2] at this
    obtain ⟨r0, hr0m, hcr0_eq⟩ := hcr_eq4 0 h04
    obtain ⟨r2, hr2m, hcr2_eq⟩ := hcr_eq4 2 h24
    have hr0_priv : r0 ∈ cr 0 \ P0 := mem_of_mem_erase hr0m
    have hr2_priv : r2 ∈ cr 2 \ P0 := mem_of_mem_erase hr2m
    have hr0_ne_p : ∀ j : Fin 5, r0 ≠ p j := fun j h => (mem_sdiff.mp hr0_priv).2 (h ▸ mem_image.mpr ⟨j + rot, mem_univ _, rfl⟩)
    have hr2_ne_p : ∀ j : Fin 5, r2 ≠ p j := fun j h => (mem_sdiff.mp hr2_priv).2 (h ▸ mem_image.mpr ⟨j + rot, mem_univ _, rfl⟩)
    have hr0_ne_q : ∀ j : Fin 5, r0 ≠ q j := fun j h => by
      by_cases hj : j = 0
      · exact ne_of_mem_erase hr0m (hj ▸ h)
      · exact disjoint_left.mp (hpriv_disj 0 j (Ne.symm hj)) hr0_priv (h ▸ hq_mem j)
    have hr2_ne_q : ∀ j : Fin 5, r2 ≠ q j := fun j h => by
      by_cases hj : j = 2
      · exact ne_of_mem_erase hr2m (hj ▸ h)
      · exact disjoint_left.mp (hpriv_disj 2 j (Ne.symm hj)) hr2_priv (h ▸ hq_mem j)
    have hr02 : r0 ≠ r2 := fun h => disjoint_left.mp (hpriv_disj 0 2 (by decide)) hr0_priv (h ▸ hr2_priv)
    let v : Fin 12 → Fin 13 := fun j =>
      if h : j.1 < 5 then p ⟨j.1, h⟩
      else if h2 : j.1 < 10 then q ⟨j.1 - 5, by omega⟩
      else if j.1 = 10 then r0 else r2
    have hv_inj : Function.Injective v := by
      intro a b h; apply Fin.ext; dsimp only [v] at h
      by_cases ha1 : a.1 < 5 <;> by_cases hb1 : b.1 < 5 <;> simp only [ha1, hb1, ↓reduceDIte] at h
      · exact congrArg (fun z : Fin 5 => z.1) (hp_inj h)
      · by_cases hb2 : b.1 < 10 <;> simp only [hb2, ↓reduceDIte] at h
        · exact absurd h.symm (hq_ne_p _ _)
        · by_cases hb3 : b.1 = 10 <;> simp only [hb3, ↓reduceIte] at h
          · exact absurd h.symm (hr0_ne_p _)
          · exact absurd h.symm (hr2_ne_p _)
      · by_cases ha2 : a.1 < 10 <;> simp only [ha2, ↓reduceDIte] at h
        · exact absurd h (hq_ne_p _ _)
        · by_cases ha3 : a.1 = 10 <;> simp only [ha3, ↓reduceIte] at h
          · exact absurd h (hr0_ne_p _)
          · exact absurd h (hr2_ne_p _)
      · by_cases ha2 : a.1 < 10 <;> by_cases hb2 : b.1 < 10 <;> simp only [ha2, hb2, ↓reduceDIte] at h
        · have hq := congrArg (fun z : Fin 5 => z.1) (hq_inj h); dsimp only at hq; omega
        · by_cases hb3 : b.1 = 10 <;> simp only [hb3, ↓reduceIte] at h
          · exact absurd h.symm (hr0_ne_q _)
          · exact absurd h.symm (hr2_ne_q _)
        · by_cases ha3 : a.1 = 10 <;> simp only [ha3, ↓reduceIte] at h
          · exact absurd h (hr0_ne_q _)
          · exact absurd h (hr2_ne_q _)
        · by_cases ha3 : a.1 = 10 <;> by_cases hb3 : b.1 = 10 <;> simp only [ha3, hb3, ↓reduceIte] at h
          · omega
          · exact absurd h hr02
          · exact absurd h.symm hr02
          · omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_inj (by omega : 12 ≤ 13) v hv_inj
    have hσp : ∀ i : Fin 5, σ.symm (p i) = ⟨i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨i.1, by omega⟩; simpa [v, i.2] using this.symm
    have hσq : ∀ i : Fin 5, σ.symm (q i) = ⟨5 + i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]
      have := hσ ⟨5 + i.1, by omega⟩
      have h1 : ¬ (5 + i.1 < 5) := by omega
      have h2 : 5 + i.1 < 10 := by omega
      have hsub : 5 + i.1 - 5 = i.1 := by omega
      simpa [v, h1, h2, hsub] using this.symm
    have hσr0 : σ.symm r0 = 10 := by
      apply σ.injective; rw [σ.apply_symm_apply]; have := hσ ⟨10, by omega⟩; simpa [v] using this.symm
    have hσr2 : σ.symm r2 = 11 := by
      apply σ.injective; rw [σ.apply_symm_apply]; have := hσ ⟨11, by omega⟩; simpa [v] using this.symm
    refine hnorm_finish σ baseC5_3 2 false c5_case3_ok (by omega) ?_ (by decide)
    intro bm hbm
    simp only [baseC5_3, List.mem_cons, List.not_mem_nil, or_false] at hbm
    rcases hbm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [hcr0_eq]; simp only [image_insert, image_singleton, hσp, hσq, hσr0]; rw [maskOf_mk4]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨1, by rw [hcr_eq3 1 (h3_other 1 (by decide) (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨2, by rw [hcr2_eq]; simp only [image_insert, image_singleton, hσp, hσq, hσr2]; rw [maskOf_mk4]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨3, by rw [hcr_eq3 3 (h3_other 3 (by decide) (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩
    · exact ⟨4, by rw [hcr_eq3 4 (h3_other 4 (by decide) (by decide))]; simp only [image_insert, image_singleton, hσp, hσq]; rw [maskOf_mk3]; simp only [Fin.val_mk]; decide⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro L L3 _hsize hlin _hcov hle13 hb4 hn4 hc5
  obtain ⟨c, K, hcL, hcinj, hc_disj, hc_inter, hKL, hK4, hKdisjC, hKint, hKhit⟩ := hc5
  exact C5_K4_7col_of_n4_le_4 L hlin hle13 hb4 hn4 c hcL hcinj hc_disj hc_inter K hKL hK4 hKdisjC hKint hKhit
