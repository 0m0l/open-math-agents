import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Local quadruple-trace selective-extension obstruction for four-element members of union-closed
counterexamples (mo-514705.R1.H2.R1.H1.R1.H4.R1.H3).

Partitioning the family by the outside part X \ S produces union-closed trace fibers on S
containing S itself. Because two-element traces contribute 4 - 2 * 2 = 0 to the quadruple
trace defect, the fiber defect depends only on the empty trace, the four singleton traces,
and the four three-element traces, and is bounded above by twice the number of selective
one-point extensions into S.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H3

open Finset

private abbrev Trace := Finset (Fin 4)
private abbrev TraceFamily := Finset Trace

private lemma trace_univ : (univ : TraceFamily) =
    {∅, {0}, {1}, {2}, {3},
     {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
     {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, (univ : Trace)} := by
  decide +kernel

private def memberBit (P : TraceFamily) (T : Trace) : Bool := decide (T ∈ P)

private def bit (b : Bool) : ℤ := if b then 1 else 0

private def maskDefect4 (e a0 a1 a2 a3 t012 t013 t023 t123 : Bool) : ℤ :=
  4 * bit e + 2 * (bit a0 + bit a1 + bit a2 + bit a3) -
    2 * (bit t012 + bit t013 + bit t023 + bit t123) - 4

private def maskSelective4 (e a0 a1 a2 a3 : Bool) : ℤ :=
  if e && !(a0 && a1 && a2 && a3) then
    2 * (bit a0 + bit a1 + bit a2 + bit a3)
  else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 512 in
private lemma mask_profile4 :
    ∀ e a0 a1 a2 a3 t012 t013 t023 t123 : Bool,
      (a0 = true → a1 = true → a2 = true → t012 = true) →
      (a0 = true → a1 = true → a3 = true → t013 = true) →
      (a0 = true → a2 = true → a3 = true → t023 = true) →
      (a1 = true → a2 = true → a3 = true → t123 = true) →
      maskDefect4 e a0 a1 a2 a3 t012 t013 t023 t123 ≤
        maskSelective4 e a0 a1 a2 a3 := by
  intro e a0 a1 a2 a3
  cases e <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide +kernel

private lemma defect4_eq_mask (P : TraceFamily) (hTop : univ ∈ P) :
    (4 : ℤ) * P.card - 2 * (∑ T ∈ P, (T.card : ℤ)) =
      maskDefect4 (memberBit P ∅)
        (memberBit P {0}) (memberBit P {1}) (memberBit P {2}) (memberBit P {3})
        (memberBit P {0, 1, 2}) (memberBit P {0, 1, 3})
        (memberBit P {0, 2, 3}) (memberBit P {1, 2, 3}) := by
  have hList :
      (([∅, {0}, {1}, {2}, {3},
         {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
         {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, (univ : Trace)] : List Trace).toFinset) =
        (univ : TraceFamily) := by
    decide +kernel
  have hNodup :
      (([∅, {0}, {1}, {2}, {3},
         {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
         {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, (univ : Trace)] : List Trace).Nodup) := by
    decide +kernel
  have hCards :
      (∅ : Trace).card = 0 ∧
      ({0} : Trace).card = 1 ∧ ({1} : Trace).card = 1 ∧
      ({2} : Trace).card = 1 ∧ ({3} : Trace).card = 1 ∧
      ({0, 1} : Trace).card = 2 ∧ ({0, 2} : Trace).card = 2 ∧ ({0, 3} : Trace).card = 2 ∧
      ({1, 2} : Trace).card = 2 ∧ ({1, 3} : Trace).card = 2 ∧ ({2, 3} : Trace).card = 2 ∧
      ({0, 1, 2} : Trace).card = 3 ∧ ({0, 1, 3} : Trace).card = 3 ∧
      ({0, 2, 3} : Trace).card = 3 ∧ ({1, 2, 3} : Trace).card = 3 ∧
      (univ : Trace).card = 4 := by
    decide +kernel
  calc
    _ = ∑ T ∈ P, (4 - 2 * (T.card : ℤ)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (P.card : ℤ)]
    _ = ∑ T : Trace, if T ∈ P then (4 - 2 * (T.card : ℤ)) else 0 := by
      rw [← sum_filter]
      congr 1
      ext T
      simp
    _ = (([∅, {0}, {1}, {2}, {3},
           {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
           {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, (univ : Trace)] : List Trace).map
          (fun T => if T ∈ P then (4 - 2 * (T.card : ℤ)) else 0)).sum := by
      rw [← List.sum_toFinset _ hNodup, hList]
    _ = _ := by
      rcases hCards with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
      simp only [List.map, List.sum_cons, List.sum_nil,
        c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
        hTop, if_true, maskDefect4, bit, memberBit, decide_eq_true_eq]
      norm_num
      have e1 : (if ({0} : Trace) ∈ P then (2 : ℤ) else 0) = 2 * (if ({0} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      have e2 : (if ({1} : Trace) ∈ P then (2 : ℤ) else 0) = 2 * (if ({1} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      have e3 : (if ({2} : Trace) ∈ P then (2 : ℤ) else 0) = 2 * (if ({2} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      have e4 : (if ({3} : Trace) ∈ P then (2 : ℤ) else 0) = 2 * (if ({3} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      have e5 : (if ({0, 1, 2} : Trace) ∈ P then (-2 : ℤ) else 0) = -2 * (if ({0, 1, 2} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      have e6 : (if ({0, 1, 3} : Trace) ∈ P then (-2 : ℤ) else 0) = -2 * (if ({0, 1, 3} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      have e7 : (if ({0, 2, 3} : Trace) ∈ P then (-2 : ℤ) else 0) = -2 * (if ({0, 2, 3} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      have e8 : (if ({1, 2, 3} : Trace) ∈ P then (-2 : ℤ) else 0) = -2 * (if ({1, 2, 3} : Trace) ∈ P then 1 else 0) := by split_ifs <;> rfl
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
      ring

private lemma member_triple_union {P : TraceFamily}
    (hU : ∀ X ∈ P, ∀ Y ∈ P, X ∪ Y ∈ P) {a b c : Fin 4}
    (ha : memberBit P {a} = true) (hb : memberBit P {b} = true) (hc : memberBit P {c} = true) :
    memberBit P {a, b, c} = true := by
  have hab : ({a, b} : Trace) ∈ P := by
    simpa [Finset.singleton_union] using
      hU {a} (of_decide_eq_true ha) {b} (of_decide_eq_true hb)
  have habc : ({a, b, c} : Trace) ∈ P := by
    have heq : ({a, b} : Trace) ∪ {c} = {a, b, c} := by
      ext x
      simp
    rw [← heq]
    exact hU {a, b} hab {c} (of_decide_eq_true hc)
  exact decide_eq_true habc

lemma prove_h3 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1.H3 := by
  classical
  intro m F S huc hSF hS4 hS_low
  let e : Fin 4 ↪ Fin m := (S.orderEmbOfFin hS4).toEmbedding
  have heS : (univ : Finset (Fin 4)).map e = S := by
    ext x
    have hr := Set.ext_iff.mp (Finset.range_orderEmbOfFin S hS4) x
    simp [e] at hr ⊢
  have hei (i : Fin 4) : e i ∈ S := by
    rw [← heS]
    exact mem_map_of_mem e (mem_univ i)
  let tr (X : Finset (Fin m)) : Trace := (univ : Trace).filter (fun i => e i ∈ X)
  let out (X : Finset (Fin m)) : Finset (Fin m) := X \ S
  let keys := F.image out
  let fiber (B : Finset (Fin m)) := F.filter (fun X => out X = B)
  let patterns (B : Finset (Fin m)) : TraceFamily := (fiber B).image tr
  let good := (F ×ˢ S).filter (fun p =>
    Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))
  change 2 ≤ good.card
  have hInj (B : Finset (Fin m)) : Set.InjOn tr (fiber B : Set (Finset (Fin m))) := by
    intro X hX Y hY hEq
    have hx := (mem_filter.mp (show X ∈ fiber B from hX)).2
    have hy := (mem_filter.mp (show Y ∈ fiber B from hY)).2
    ext a
    by_cases ha : a ∈ S
    · rw [← heS] at ha
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      have h : i ∈ tr X ↔ i ∈ tr Y := by rw [hEq]
      simpa [tr] using h
    · have h : a ∈ out X ↔ a ∈ out Y := by rw [hx, hy]
      simpa [out, ha] using h
  have hOutUnion (X Y : Finset (Fin m)) : out (X ∪ Y) = out X ∪ out Y := by
    ext a
    simp [out, or_and_right]
  have hTrUnion (X Y : Finset (Fin m)) : tr (X ∪ Y) = tr X ∪ tr Y := by
    ext i
    simp [tr]
  have hClosed (B : Finset (Fin m)) : ∀ X ∈ patterns B, ∀ Y ∈ patterns B,
      X ∪ Y ∈ patterns B := by
    intro X hX Y hY
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hX
    obtain ⟨V, hV, rfl⟩ := mem_image.mp hY
    obtain ⟨hUF, hUB⟩ := mem_filter.mp hU
    obtain ⟨hVF, hVB⟩ := mem_filter.mp hV
    refine mem_image.mpr ⟨U ∪ V, mem_filter.mpr ⟨huc U hUF V hVF, ?_⟩, hTrUnion U V⟩
    rw [hOutUnion, hUB, hVB, union_idempotent]
  have hTop (B : Finset (Fin m)) (hB : B ∈ keys) : univ ∈ patterns B := by
    obtain ⟨X, hX, hx⟩ := mem_image.mp hB
    refine mem_image.mpr ⟨X ∪ S, mem_filter.mpr ⟨huc X hX S hSF, ?_⟩, ?_⟩
    · rw [hOutUnion, hx]
      simp [out]
    · ext i
      simp [tr, hei i]
  have hFiberBound (B : Finset (Fin m)) (hB : B ∈ keys) :
      (4 : ℤ) * (patterns B).card - 2 * (∑ T ∈ patterns B, (T.card : ℤ)) ≤
        2 * ∑ j : Fin 4, (if (B, e j) ∈ good then (1 : ℤ) else 0) := by
    let P := patterns B
    have hD1 := defect4_eq_mask P (hTop B hB)
    have hD2 := mask_profile4 (memberBit P ∅)
      (memberBit P {0}) (memberBit P {1}) (memberBit P {2}) (memberBit P {3})
      (memberBit P {0, 1, 2}) (memberBit P {0, 1, 3})
      (memberBit P {0, 2, 3}) (memberBit P {1, 2, 3})
      (member_triple_union (hClosed B))
      (member_triple_union (hClosed B))
      (member_triple_union (hClosed B))
      (member_triple_union (hClosed B))
    refine (hD1.le.trans hD2).trans ?_
    dsimp [maskSelective4]
    by_cases hcond :
        (memberBit P ∅ &&
          !(memberBit P {0} && memberBit P {1} && memberBit P {2} && memberBit P {3})) = true
    · rw [if_pos hcond]
      have hAnd := Bool.and_eq_true_iff.mp hcond
      have hEmpty : ∅ ∈ P := of_decide_eq_true hAnd.1
      obtain ⟨X, hX, hTrace⟩ := mem_image.mp hEmpty
      obtain ⟨hXF, hXB⟩ := mem_filter.mp hX
      have hDisjX : Disjoint X S := Finset.disjoint_left.mpr fun a ha hSa => by
        rw [← heS] at hSa
        obtain ⟨i, _, rfl⟩ := mem_map.mp hSa
        have hi : i ∈ tr X := mem_filter.mpr ⟨mem_univ i, ha⟩
        rw [hTrace] at hi
        exact notMem_empty i hi
      have hEqX : X = B := ((sdiff_eq_left.mpr hDisjX).symm).trans hXB
      have hBF : B ∈ F := hEqX ▸ hXF
      have hDisjB : Disjoint B S := hEqX ▸ hDisjX
      have hex_not : ∃ k : Fin 4, ({k} : Trace) ∉ P := by
        by_contra! hall
        have hb0 : memberBit P {0} = true := decide_eq_true (hall 0)
        have hb1 : memberBit P {1} = true := decide_eq_true (hall 1)
        have hb2 : memberBit P {2} = true := decide_eq_true (hall 2)
        have hb3 : memberBit P {3} = true := decide_eq_true (hall 3)
        have hfalse := hAnd.2
        simp [hb0, hb1, hb2, hb3] at hfalse
      obtain ⟨k, hkP⟩ := hex_not
      have hnot_ins : insert (e k) B ∉ F := by
        intro hins
        have h_out_ins : out (insert (e k) B) = B := by
          ext x
          simp only [out, mem_sdiff, mem_insert]
          constructor
          · rintro ⟨rfl | hxB, hxS⟩
            · exact (hxS (hei k)).elim
            · exact hxB
          · intro hxB
            exact ⟨Or.inr hxB, Finset.disjoint_left.mp hDisjB hxB⟩
        have h_tr_ins : tr (insert (e k) B) = {k} := by
          ext l
          have hlB : e l ∉ B := Finset.disjoint_right.mp hDisjB (hei l)
          simp [tr, hlB, e.injective.eq_iff]
        exact hkP (mem_image.mpr ⟨insert (e k) B, mem_filter.mpr ⟨hins, h_out_ins⟩, h_tr_ins⟩)
      have hPoint (j : Fin 4) :
          bit (memberBit P {j}) ≤ (if (B, e j) ∈ good then (1 : ℤ) else 0) := by
        by_cases hj : memberBit P {j} = true
        · have hjPat : ({j} : Trace) ∈ P := of_decide_eq_true hj
          obtain ⟨Y, hYfib, hYtr⟩ := mem_image.mp hjPat
          obtain ⟨hYF, hYB⟩ := mem_filter.mp hYfib
          have hYeq : Y = insert (e j) B := by
            ext x
            by_cases hxS : x ∈ S
            · rw [← heS] at hxS
              obtain ⟨l, _, rfl⟩ := mem_map.mp hxS
              have hlB : e l ∉ B := Finset.disjoint_right.mp hDisjB (hei l)
              have hlY : l ∈ tr Y ↔ e l ∈ Y := by simp [tr]
              rw [hYtr, mem_singleton] at hlY
              simp only [mem_insert, hlB, or_false, e.injective.eq_iff]
              exact hlY.symm
            · have hnej : x ≠ e j := fun h => hxS (h ▸ hei j)
              have hxout : x ∈ Y ↔ x ∈ out Y := by simp [out, hxS]
              rw [hYB] at hxout
              simp [mem_insert, hnej, hxout]
          have hmemGood : (B, e j) ∈ good :=
            mem_filter.mpr ⟨mem_product.mpr ⟨hBF, hei j⟩,
              hDisjB, hYeq ▸ hYF, ⟨e k, hei k, hnot_ins⟩⟩
          simp [bit, hj, hmemGood]
        · have hjf : memberBit P {j} = false := Bool.eq_false_iff.mpr hj
          rw [hjf]
          dsimp [bit]
          split_ifs <;> omega
      have hFin4Sum :
          bit (memberBit P {0}) + bit (memberBit P {1}) +
            bit (memberBit P {2}) + bit (memberBit P {3}) =
          ∑ j : Fin 4, bit (memberBit P {j}) := by
        rw [Fin.sum_univ_four]
      rw [hFin4Sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hPoint j)) (by norm_num)
    · rw [if_neg hcond]
      have hnonneg : (0 : ℤ) ≤ ∑ j : Fin 4, (if (B, e j) ∈ good then (1 : ℤ) else 0) :=
        sum_nonneg (fun j _ => by split_ifs <;> omega)
      linarith
  have hCardSum : (∑ B ∈ keys, ((patterns B).card : ℤ)) = (F.card : ℤ) := by
    calc
      _ = ∑ B ∈ keys, ∑ _X ∈ fiber B, (1 : ℤ) := by
        apply sum_congr rfl
        intro B _
        rw [card_image_of_injOn (hInj B)]
        simp
      _ = ∑ _X ∈ F, (1 : ℤ) :=
        sum_fiberwise_of_maps_to (s := F) (t := keys) (g := out)
          (fun X hX => mem_image_of_mem out hX) _
      _ = _ := by simp
  have hTraceSum :
      (∑ B ∈ keys, ∑ T ∈ patterns B, (T.card : ℤ)) =
        ∑ i : Fin 4, ((F.filter (fun X => e i ∈ X)).card : ℤ) := by
    calc
      _ = ∑ B ∈ keys, ∑ X ∈ fiber B, ((tr X).card : ℤ) := by
        apply sum_congr rfl
        intro B _
        exact sum_image (hInj B)
      _ = ∑ X ∈ F, ((tr X).card : ℤ) :=
        sum_fiberwise_of_maps_to (s := F) (t := keys) (g := out)
          (fun X hX => mem_image_of_mem out hX) _
      _ = _ := by
        simp only [tr, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact sum_comm
  have hPairCount :
      (∑ B ∈ keys, ∑ j : Fin 4, (if (B, e j) ∈ good then (1 : ℤ) else 0)) ≤ (good.card : ℤ) := by
    let dom := (keys ×ˢ (univ : Finset (Fin 4))).filter (fun p => (p.1, e p.2) ∈ good)
    have hEqDom :
        (∑ B ∈ keys, ∑ j : Fin 4, (if (B, e j) ∈ good then (1 : ℤ) else 0)) = (dom.card : ℤ) := by
      rw [← sum_product']
      simp only [dom, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hEqDom]
    have hLe : dom.card ≤ good.card := by
      refine card_le_card_of_injOn (fun p => (p.1, e p.2)) ?_ ?_
      · intro p hp
        exact (mem_filter.mp hp).2
      · intro p _ q _ hEq
        dsimp only at hEq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
        exact Prod.ext h1 (e.injective h2)
    exact_mod_cast hLe
  have hL (i : Fin 4) : (1 : ℤ) ≤
      (F.card : ℤ) - 2 * ((F.filter (fun X => e i ∈ X)).card : ℤ) := by
    have hi := hS_low (e i) (hei i)
    omega
  have hGlobal : (4 : ℤ) ≤
      4 * (F.card : ℤ) - 2 * (∑ i : Fin 4, ((F.filter (fun X => e i ∈ X)).card : ℤ)) := by
    calc
      (4 : ℤ) = ∑ _i : Fin 4, (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin 4, ((F.card : ℤ) - 2 * ((F.filter (fun X => e i ∈ X)).card : ℤ)) :=
        sum_le_sum (fun i _ => hL i)
      _ = _ := by simp [sum_sub_distrib, ← mul_sum]
  have hRes : (4 : ℤ) ≤ 2 * (good.card : ℤ) := by
    calc
      (4 : ℤ) ≤ 4 * (F.card : ℤ) - 2 * (∑ i : Fin 4, ((F.filter (fun X => e i ∈ X)).card : ℤ)) :=
        hGlobal
      _ = ∑ B ∈ keys, (4 * ((patterns B).card : ℤ) - 2 * (∑ T ∈ patterns B, (T.card : ℤ))) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hCardSum, hTraceSum]
      _ ≤ ∑ B ∈ keys, (2 * ∑ j : Fin 4, (if (B, e j) ∈ good then (1 : ℤ) else 0)) :=
        sum_le_sum (fun B hB => hFiberBound B hB)
      _ = 2 * ∑ B ∈ keys, ∑ j : Fin 4, (if (B, e j) ∈ good then (1 : ℤ) else 0) := by
        rw [← mul_sum]
      _ ≤ 2 * (good.card : ℤ) :=
        mul_le_mul_of_nonneg_left hPairCount (by norm_num)
  omega

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1.H3 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H3.prove_h3
