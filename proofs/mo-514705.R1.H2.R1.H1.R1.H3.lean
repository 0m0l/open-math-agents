import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Local triple-trace obstruction for three-element members of union-closed counterexamples
(mo-514705.R1.H2.R1.H1.R1.H3).

Partitioning the family by the part outside a three-element member S produces union-closed
trace fibers on S containing S itself. Every fiber has trace defect at most one, and positive
defect forces the trace family to equal S together with the powerset of a nonempty proper
subset of S, yielding a disjoint family member with both present and absent one-point
extensions into S.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H3

open Finset

private abbrev Trace := Finset (Fin 3)
private abbrev TraceFamily := Finset Trace

private lemma trace_univ : (univ : TraceFamily) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, (univ : Trace)} := by
  decide +kernel

private def memberBit (P : TraceFamily) (T : Trace) : Bool := decide (T ∈ P)

private def bit (b : Bool) : ℤ := if b then 1 else 0

private def maskDefect (e a b c ab ac bc : Bool) : ℤ :=
  3 * bit e + bit a + bit b + bit c - bit ab - bit ac - bit bc - 3

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 512 in
private lemma mask_profile :
    ∀ e a b c ab ac bc : Bool,
      (a = true → b = true → ab = true) →
      (a = true → c = true → ac = true) →
      (b = true → c = true → bc = true) →
      maskDefect e a b c ab ac bc ≤ 1 ∧
        (0 < maskDefect e a b c ab ac bc →
          e = true ∧ (a = true ∨ b = true ∨ c = true) ∧
          ¬ (a = true ∧ b = true ∧ c = true) ∧
          ab = (a && b) ∧ ac = (a && c) ∧ bc = (b && c)) := by
  intro e a b c
  cases e <;> cases a <;> cases b <;> cases c <;> decide +kernel

private lemma defect_eq_mask (P : TraceFamily) (hTop : univ ∈ P) :
    (3 : ℤ) * P.card - 2 * (∑ T ∈ P, (T.card : ℤ)) =
      maskDefect (memberBit P ∅) (memberBit P {0}) (memberBit P {1}) (memberBit P {2})
        (memberBit P {0, 1}) (memberBit P {0, 2}) (memberBit P {1, 2}) := by
  calc
    _ = ∑ T ∈ P, (3 - 2 * (T.card : ℤ)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (P.card : ℤ)]
    _ = ∑ T : Trace, if T ∈ P then (3 - 2 * (T.card : ℤ)) else 0 := by
      rw [← sum_filter]
      congr 1
      ext T
      simp
    _ = _ := by
      rw [trace_univ]
      have h0 : (∅ : Trace) ∉ ({ {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, univ } : TraceFamily) :=
        by decide +kernel
      have h1 : ({0} : Trace) ∉ ({ {1}, {2}, {0, 1}, {0, 2}, {1, 2}, univ } : TraceFamily) :=
        by decide +kernel
      have h2 : ({1} : Trace) ∉ ({ {2}, {0, 1}, {0, 2}, {1, 2}, univ } : TraceFamily) :=
        by decide +kernel
      have h3 : ({2} : Trace) ∉ ({ {0, 1}, {0, 2}, {1, 2}, univ } : TraceFamily) :=
        by decide +kernel
      have h4 : ({0, 1} : Trace) ∉ ({ {0, 2}, {1, 2}, univ } : TraceFamily) := by decide +kernel
      have h5 : ({0, 2} : Trace) ∉ ({ {1, 2}, univ } : TraceFamily) := by decide +kernel
      have h6 : ({1, 2} : Trace) ∉ ({univ} : TraceFamily) := by decide +kernel
      have h01 : (0 : Fin 3) ≠ 1 := by decide +kernel
      have h02 : (0 : Fin 3) ≠ 2 := by decide +kernel
      have h12 : (1 : Fin 3) ≠ 2 := by decide +kernel
      simp only [sum_insert h0, sum_insert h1, sum_insert h2, sum_insert h3, sum_insert h4,
        sum_insert h5, sum_insert h6, sum_singleton, card_empty, card_singleton, card_pair h01,
        card_pair h02, card_pair h12, card_univ, Fintype.card_fin, hTop, if_true,
        maskDefect, bit, memberBit, decide_eq_true_eq]
      split_ifs <;> decide +kernel

private lemma member_singleton_union {P : TraceFamily}
    (hU : ∀ X ∈ P, ∀ Y ∈ P, X ∪ Y ∈ P) {a b : Fin 3}
    (ha : memberBit P {a} = true) (hb : memberBit P {b} = true) :
    memberBit P {a, b} = true := by
  simpa [memberBit, Finset.singleton_union] using
    hU {a} (of_decide_eq_true ha) {b} (of_decide_eq_true hb)

private lemma mem_pair_iff_of_bits {P : TraceFamily} {i j : Fin 3}
    (h : memberBit P {i, j} = (memberBit P {i} && memberBit P {j})) :
    ({i, j} : Trace) ∈ P ↔ ({i} : Trace) ∈ P ∧ ({j} : Trace) ∈ P := by
  have heq : (memberBit P {i, j} = true) ↔
      (memberBit P {i} && memberBit P {j}) = true := by rw [h]
  simpa only [Bool.and_eq_true, memberBit, decide_eq_true_eq] using heq

private lemma family_eq_insert_powerset (P : TraceFamily) (hTop : univ ∈ P)
    (hE : memberBit P ∅ = true)
    (hAB : memberBit P {0, 1} = (memberBit P {0} && memberBit P {1}))
    (hAC : memberBit P {0, 2} = (memberBit P {0} && memberBit P {2}))
    (hBC : memberBit P {1, 2} = (memberBit P {1} && memberBit P {2})) :
    P = insert univ ((univ : Trace).filter (fun i => ({i} : Trace) ∈ P)).powerset := by
  have sc (i : Fin 3) : ({i} : Trace) ≠ univ := by
    intro he
    have h := congrArg Finset.card he
    simp at h
  have pc {i j : Fin 3} (hij : i ≠ j) : ({i, j} : Trace) ≠ univ := by
    intro he
    have h := congrArg Finset.card he
    simp [Finset.card_pair hij] at h
  have eTop : (∅ : Trace) ≠ univ := by decide +kernel
  ext T
  have hT : T ∈ (univ : TraceFamily) := mem_univ T
  rw [trace_univ] at hT
  simp only [mem_insert, mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [eTop, of_decide_eq_true hE]
  · simp [sc]
  · simp [sc]
  · simp [sc]
  · simp [pc (by decide +kernel : (0 : Fin 3) ≠ 1), Finset.insert_subset_iff, mem_pair_iff_of_bits hAB]
  · simp [pc (by decide +kernel : (0 : Fin 3) ≠ 2), Finset.insert_subset_iff, mem_pair_iff_of_bits hAC]
  · simp [pc (by decide +kernel : (1 : Fin 3) ≠ 2), Finset.insert_subset_iff, mem_pair_iff_of_bits hBC]
  · simp [hTop]

private def smallPattern (P : TraceFamily) : Prop :=
  ∃ T : Trace, T.Nonempty ∧ T ≠ univ ∧ P = insert univ T.powerset

private lemma trace_defect_le_indicator (P : TraceFamily)
    (hU : ∀ X ∈ P, ∀ Y ∈ P, X ∪ Y ∈ P) (hTop : univ ∈ P) :
    [Decidable (smallPattern P)] →
    (3 : ℤ) * P.card - 2 * (∑ T ∈ P, (T.card : ℤ)) ≤
      if smallPattern P then 1 else 0 := by
  intro _
  rw [defect_eq_mask P hTop]
  have h := mask_profile (memberBit P ∅) (memberBit P {0}) (memberBit P {1}) (memberBit P {2})
    (memberBit P {0, 1}) (memberBit P {0, 2}) (memberBit P {1, 2})
    (member_singleton_union hU) (member_singleton_union hU) (member_singleton_union hU)
  split_ifs with hsp
  · exact h.1
  · refine le_of_not_gt fun hpos => hsp ?_
    obtain ⟨hE, hAny, hNotAll, hAB, hAC, hBC⟩ := h.2 hpos
    let R := (univ : Trace).filter (fun i => ({i} : Trace) ∈ P)
    have hMem (i : Fin 3) : i ∈ R ↔ ({i} : Trace) ∈ P := by simp [R]
    refine ⟨R, ?_, ?_, family_eq_insert_powerset P hTop hE hAB hAC hBC⟩
    · rcases hAny with h0 | h1 | h2
      · exact ⟨0, (hMem 0).mpr (of_decide_eq_true h0)⟩
      · exact ⟨1, (hMem 1).mpr (of_decide_eq_true h1)⟩
      · exact ⟨2, (hMem 2).mpr (of_decide_eq_true h2)⟩
    · intro hR
      apply hNotAll
      exact ⟨decide_eq_true ((hMem 0).mp (hR.symm ▸ mem_univ 0)),
        decide_eq_true ((hMem 1).mp (hR.symm ▸ mem_univ 1)),
        decide_eq_true ((hMem 2).mp (hR.symm ▸ mem_univ 2))⟩

lemma prove_h3 : OMA.R_mo_514705_R1_H2_R1_H1_R1.H3 := by
  classical
  intro m F S huc hSF hS3 hS_low
  let e : Fin 3 ↪ Fin m := (S.orderEmbOfFin hS3).toEmbedding
  have heS : (univ : Finset (Fin 3)).map e = S := by
    ext x
    have hr := Set.ext_iff.mp (Finset.range_orderEmbOfFin S hS3) x
    simpa [e] using hr
  have hei (i : Fin 3) : e i ∈ S := by
    rw [← heS]
    exact mem_map_of_mem e (mem_univ i)
  let tr (X : Finset (Fin m)) : Trace := (univ : Trace).filter (fun i => e i ∈ X)
  let out (X : Finset (Fin m)) : Finset (Fin m) := X \ S
  let keys := F.image out
  let fiber (B : Finset (Fin m)) := F.filter (fun X => out X = B)
  let patterns (B : Finset (Fin m)) : TraceFamily := (fiber B).image tr
  let good := F.filter (fun B =>
    Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))
  change 3 ≤ good.card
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
  have hGoodSubset : keys.filter (fun B => smallPattern (patterns B)) ⊆ good := by
    intro B hb
    obtain ⟨_, T, hTne, hTtop, hPattern⟩ := mem_filter.mp hb
    have hEmpty : ∅ ∈ patterns B := by
      rw [hPattern]
      exact mem_insert_of_mem (mem_powerset.mpr (empty_subset T))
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
    obtain ⟨j, hjT⟩ := hTne
    have hjPat : ({j} : Trace) ∈ patterns B := by
      rw [hPattern]
      exact mem_insert_of_mem (mem_powerset.mpr (singleton_subset_iff.mpr hjT))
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
    have hex_not : ∃ k : Fin 3, k ∉ T := by
      by_contra! hall
      exact hTtop (eq_univ_iff_forall.mpr hall)
    obtain ⟨k, hkT⟩ := hex_not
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
      have hkPat : ({k} : Trace) ∈ patterns B :=
        mem_image.mpr ⟨insert (e k) B, mem_filter.mpr ⟨hins, h_out_ins⟩, h_tr_ins⟩
      rw [hPattern, mem_insert, mem_powerset, singleton_subset_iff] at hkPat
      rcases hkPat with hk_univ | hk_in
      · have hc : ({k} : Trace).card = (univ : Trace).card := congrArg Finset.card hk_univ
        simp at hc
      · exact hkT hk_in
    exact mem_filter.mpr ⟨hBF, hDisjB, ⟨e j, hei j, hYeq ▸ hYF⟩, ⟨e k, hei k, hnot_ins⟩⟩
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
        ∑ i : Fin 3, ((F.filter (fun X => e i ∈ X)).card : ℤ) := by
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
  have hIndicator : (∑ B ∈ keys, if smallPattern (patterns B) then (1 : ℤ) else 0) =
      ((keys.filter (fun B => smallPattern (patterns B))).card : ℤ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hL (i : Fin 3) : (1 : ℤ) ≤
      (F.card : ℤ) - 2 * ((F.filter (fun X => e i ∈ X)).card : ℤ) := by
    have hi := hS_low (e i) (hei i)
    omega
  have hGlobal : (3 : ℤ) ≤
      3 * (F.card : ℤ) - 2 * (∑ i : Fin 3, ((F.filter (fun X => e i ∈ X)).card : ℤ)) := by
    calc
      (3 : ℤ) = ∑ _i : Fin 3, (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin 3, ((F.card : ℤ) - 2 * ((F.filter (fun X => e i ∈ X)).card : ℤ)) :=
        sum_le_sum (fun i _ => hL i)
      _ = _ := by simp [sum_sub_distrib, ← mul_sum]
  have hRes : (3 : ℤ) ≤ (good.card : ℤ) := by
    calc
      (3 : ℤ) ≤ 3 * (F.card : ℤ) - 2 * (∑ i : Fin 3, ((F.filter (fun X => e i ∈ X)).card : ℤ)) :=
        hGlobal
      _ = ∑ B ∈ keys, (3 * ((patterns B).card : ℤ) - 2 * (∑ T ∈ patterns B, (T.card : ℤ))) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hCardSum, hTraceSum]
      _ ≤ ∑ B ∈ keys, if smallPattern (patterns B) then (1 : ℤ) else 0 :=
        sum_le_sum (fun B hB => trace_defect_le_indicator (patterns B) (hClosed B) (hTop B hB))
      _ = _ := hIndicator
      _ ≤ _ := by exact_mod_cast card_le_card hGoodSubset
  exact_mod_cast hRes

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1.H3 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H3.prove_h3
