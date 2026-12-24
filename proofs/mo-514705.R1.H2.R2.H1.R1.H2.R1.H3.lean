import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Frankl's conjecture on seven, eight and nine points when nonempty members have at least three
points.

* `Eight`: at most eight points (Poonen). A weight on a three-element member, or the uniform weight.
* `Nine`: nine points (Gao and Yu). Six configurations of the smallest members, each with an
  explicit weight and layer certificates.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H3.Eight

open Finset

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
    (hw : (0 : ℤ) ≤ ∑ A ∈ F, (2 * (∑ i ∈ A, (w i : ℤ)) - (∑ i : Fin m, (w i : ℤ)))) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  by_contra! hfail
  have hsum : ∑ i : Fin m, w i * (2 * (F.filter (i ∈ ·)).card + 1) ≤
      ∑ i : Fin m, w i * F.card :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i) (hfail i))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul] at hsum
  have htwice : (∑ i : Fin m, w i * (2 * (F.filter (i ∈ ·)).card)) =
      2 * (∑ A ∈ F, ∑ i ∈ A, w i) := by
    rw [incidence, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [htwice] at hsum
  have hexpand : (∑ A ∈ F, (2 * (∑ i ∈ A, (w i : ℤ)) - (∑ i : Fin m, (w i : ℤ)))) =
      2 * (∑ A ∈ F, ∑ i ∈ A, (w i : ℤ)) - (F.card : ℤ) * (∑ i : Fin m, (w i : ℤ)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hexpand] at hw
  have hcast : (2 * (∑ A ∈ F, ∑ i ∈ A, w i) + ∑ i : Fin m, w i : ℤ) ≤
      ((∑ i : Fin m, w i) * F.card : ℤ) := by
    exact_mod_cast hsum
  push_cast at hcast
  have hwpos : (0 : ℤ) < ∑ i : Fin m, (w i : ℤ) := by exact_mod_cast hwp
  linarith

private lemma uniform_large {m c : ℕ} (F : Finset (Finset (Fin m)))
    (hm0 : 0 < m) (hmc : m ≤ 2 * c) (hempty : ∅ ∈ F) (huniv : (univ : Finset (Fin m)) ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → c ≤ A.card) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  have huniv_ne : (univ : Finset (Fin m)) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨⟨0, hm0⟩, mem_univ _⟩
  let M := (F.erase ∅).erase univ
  have hnu : (univ : Finset (Fin m)) ∉ M := notMem_erase _ _
  have hne : (∅ : Finset (Fin m)) ∉ M := fun h => notMem_erase ∅ F (mem_of_mem_erase h)
  have hsplit : F = insert ∅ (insert univ M) := by
    dsimp [M]
    rw [insert_erase (mem_erase.mpr ⟨huniv_ne, huniv⟩), insert_erase hempty]
  have hMsum : c * M.card ≤ ∑ A ∈ M, A.card := by
    have h := sum_le_sum (s := M) (f := fun _ => c) (g := Finset.card) (fun A hA =>
      hmin A (mem_of_mem_erase (mem_of_mem_erase hA))
        (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_of_mem_erase hA)).1))
    simpa [Nat.mul_comm] using h
  apply witness F (fun _ => 1) (by simp [hm0])
  have hn0 : (∅ : Finset (Fin m)) ∉ insert univ M := by simp [huniv_ne.symm, hne]
  have hnat : F.card * m ≤ 2 * (∑ A ∈ F, A.card) := by
    rw [hsplit, card_insert_of_notMem hn0, card_insert_of_notMem hnu,
      sum_insert hn0, sum_insert hnu]
    simp only [card_empty, card_univ, Fintype.card_fin, zero_add]
    have hmul : M.card * m ≤ M.card * (2 * c) := Nat.mul_le_mul_left M.card hmc
    have hring1 : (M.card + 1 + 1) * m = M.card * m + 2 * m := by ring
    have hring2 : M.card * (2 * c) = 2 * (c * M.card) := by ring
    omega
  have hcast : ((F.card : ℤ) * (m : ℤ)) ≤ 2 * (∑ A ∈ F, (A.card : ℤ)) := by
    exact_mod_cast hnat
  push_cast
  have heq : (∑ A ∈ F, (2 * (∑ _i ∈ A, (1 : ℤ)) - (∑ _i : Fin m, (1 : ℤ)))) =
      2 * (∑ A ∈ F, (A.card : ℤ)) - (F.card : ℤ) * (m : ℤ) := by
    simp [sum_sub_distrib, ← mul_sum]
  rw [heq]
  linarith

private abbrev Trace := Finset (Fin 3)
private abbrev TraceFamily := Finset Trace

private lemma trace_univ : (univ : TraceFamily) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, (univ : Trace)} := by
  decide +kernel

private def memberBit (P : TraceFamily) (T : Trace) : Bool := decide (T ∈ P)

private def bit (b : Bool) : ℤ := if b then 1 else 0

private def maskScore (u r : ℤ) (e a b c ab ac bc : Bool) : ℤ :=
  (2 * r - u - 9) * bit e +
  (2 * r - u - 3) * (bit a + bit b + bit c) +
  (2 * r - u + 3) * (bit ab + bit ac + bit bc) +
  (2 * r - u + 9)

private lemma score_eq_mask (u r : ℤ) (P : TraceFamily) (hTop : univ ∈ P) :
    (∑ T ∈ P, (3 * (2 * (T.card : ℤ) - 3) + (2 * r - u))) =
      maskScore u r (memberBit P ∅) (memberBit P {0}) (memberBit P {1}) (memberBit P {2})
        (memberBit P {0, 1}) (memberBit P {0, 2}) (memberBit P {1, 2}) := by
  calc
    _ = ∑ T : Trace, if T ∈ P then (3 * (2 * (T.card : ℤ) - 3) + (2 * r - u)) else 0 := by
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
        maskScore, bit, memberBit, decide_eq_true_eq]
      split_ifs <;> ring

private lemma member_singleton_union {P : TraceFamily}
    (hU : ∀ X ∈ P, ∀ Y ∈ P, X ∪ Y ∈ P) {a b : Fin 3}
    (ha : memberBit P {a} = true) (hb : memberBit P {b} = true) :
    memberBit P {a, b} = true := by
  simpa [memberBit, Finset.singleton_union] using
    hU {a} (of_decide_eq_true ha) {b} (of_decide_eq_true hb)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 512 in
private lemma mask_bounds_four :
    ∀ e a b c ab ac bc : Bool,
      (a = true → b = true → ab = true) →
      (a = true → c = true → ac = true) →
      (b = true → c = true → bc = true) →
      (e = false → a = false → b = false → c = false → 0 ≤ maskScore 4 1 e a b c ab ac bc) ∧
      (e = false → 0 ≤ maskScore 4 2 e a b c ab ac bc) ∧
      (0 ≤ maskScore 4 3 e a b c ab ac bc) ∧
      (8 ≤ maskScore 4 4 e a b c ab ac bc) := by
  intro e a b c
  cases e <;> cases a <;> cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 512 in
private lemma mask_bounds_five :
    ∀ e a b c ab ac bc : Bool,
      (a = true → b = true → ab = true) →
      (a = true → c = true → ac = true) →
      (b = true → c = true → bc = true) →
      (e = false → a = false → b = false → c = false → 0 ≤ maskScore 5 1 e a b c ab ac bc) ∧
      (e = false → 0 ≤ maskScore 5 2 e a b c ab ac bc) ∧
      (0 ≤ maskScore 5 3 e a b c ab ac bc) ∧
      (0 ≤ maskScore 5 4 e a b c ab ac bc) ∧
      (10 ≤ maskScore 5 5 e a b c ab ac bc) := by
  intro e a b c
  cases e <;> cases a <;> cases b <;> cases c <;> decide +kernel

private lemma triple_case {m : ℕ} (F : Finset (Finset (Fin m)))
    (hm78 : m = 7 ∨ m = 8) (hempty : ∅ ∈ F) (huniv : (univ : Finset (Fin m)) ∈ F)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (S : Finset (Fin m)) (hSF : S ∈ F) (hS3 : S.card = 3) :
    ∃ i : Fin m, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  let w : Fin m → ℕ := fun i => if i ∈ S then 3 else 1
  have hm0 : 0 < m := by omega
  let i0 : Fin m := ⟨0, hm0⟩
  have hwp : 0 < ∑ i : Fin m, w i := by
    have h0 : 0 < w i0 := by dsimp [w]; split_ifs <;> omega
    exact lt_of_lt_of_le h0 (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i0))
  apply witness F w hwp
  have hw_univ : (∑ i : Fin m, (w i : ℤ)) = (m : ℤ) + 6 := by
    have hsplit : ∀ i : Fin m, (w i : ℤ) = (if i ∈ S then (2 : ℤ) else 0) + 1 := by
      intro i
      dsimp [w]
      split_ifs <;> norm_num
    simp_rw [hsplit, sum_add_distrib, ← sum_filter]
    have hSu : (univ : Finset (Fin m)).filter (· ∈ S) = S := by ext i; simp
    rw [hSu]
    simp [hS3]
    ring
  let e : Fin 3 ↪ Fin m := (S.orderEmbOfFin hS3).toEmbedding
  have heS : (univ : Finset (Fin 3)).map e = S := by
    ext x
    have hr := Set.ext_iff.mp (Finset.range_orderEmbOfFin S hS3) x
    simp [e] at hr ⊢
  have hei (i : Fin 3) : e i ∈ S := by
    rw [← heS]
    exact mem_map_of_mem e (mem_univ i)
  let tr (X : Finset (Fin m)) : Trace := (univ : Trace).filter (fun i => e i ∈ X)
  let out (X : Finset (Fin m)) : Finset (Fin m) := X \ S
  have htr_card (A : Finset (Fin m)) : (tr A).card = (A ∩ S).card := by
    have hmap : (tr A).map e = A ∩ S := by
      ext x
      simp only [mem_map, tr, mem_filter, mem_univ, true_and, mem_inter]
      constructor
      · rintro ⟨i, hiA, rfl⟩
        exact ⟨hiA, hei i⟩
      · rintro ⟨hxA, hxS⟩
        rw [← heS] at hxS
        obtain ⟨i, _, rfl⟩ := mem_map.mp hxS
        exact ⟨i, hxA, rfl⟩
    rw [← hmap, card_map]
  have hw_set (A : Finset (Fin m)) :
      2 * (∑ i ∈ A, (w i : ℤ)) - (∑ i : Fin m, (w i : ℤ)) =
        3 * (2 * ((tr A).card : ℤ) - 3) + (2 * ((out A).card : ℤ) - ((m : ℤ) - 3)) := by
    have hsplit : ∀ i ∈ A, (w i : ℤ) = (if i ∈ S then (2 : ℤ) else 0) + 1 := by
      intro i _
      dsimp [w]
      split_ifs <;> norm_num
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_filter]
    have hAS : A.filter (· ∈ S) = A ∩ S := by ext i; simp
    have hcardA : A.card = (A ∩ S).card + (A \ S).card :=
      (card_inter_add_card_sdiff A S).symm
    rw [hAS, hw_univ, htr_card A]
    simp only [sum_const, nsmul_eq_mul, out, hcardA]
    push_cast
    ring
  simp_rw [hw_set]
  let U := (univ : Finset (Fin m)) \ S
  have hUcard : U.card = m - 3 := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS3]
  let fiber (B : Finset (Fin m)) := F.filter (fun X => out X = B)
  let patterns (B : Finset (Fin m)) : TraceFamily := (fiber B).image tr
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
    obtain ⟨X₁, hX₁, rfl⟩ := mem_image.mp hX
    obtain ⟨Y₁, hY₁, rfl⟩ := mem_image.mp hY
    obtain ⟨hX₁F, hX₁B⟩ := mem_filter.mp hX₁
    obtain ⟨hY₁F, hY₁B⟩ := mem_filter.mp hY₁
    refine mem_image.mpr ⟨X₁ ∪ Y₁, mem_filter.mpr ⟨huc X₁ hX₁F Y₁ hY₁F, ?_⟩, hTrUnion X₁ Y₁⟩
    rw [hOutUnion, hX₁B, hY₁B, union_idempotent]
  have hTop_of_nonempty (B : Finset (Fin m)) (hneB : (fiber B).Nonempty) :
      univ ∈ patterns B := by
    obtain ⟨X, hX⟩ := hneB
    obtain ⟨hXF, hXB⟩ := mem_filter.mp hX
    refine mem_image.mpr ⟨X ∪ S, mem_filter.mpr ⟨huc X hXF S hSF, ?_⟩, ?_⟩
    · rw [hOutUnion, hXB]
      simp [out]
    · ext i
      simp [tr, hei i]
  have hmin_trace (B : Finset (Fin m)) (T : Trace) (hT : T ∈ patterns B)
      (hpos : 0 < T.card + B.card) : 3 ≤ T.card + B.card := by
    obtain ⟨A, hAfib, rfl⟩ := mem_image.mp hT
    obtain ⟨hAF, hAB⟩ := mem_filter.mp hAfib
    have hcardA : A.card = (tr A).card + B.card := by
      rw [htr_card A, ← hAB]
      exact (card_inter_add_card_sdiff A S).symm
    have hAne : A.Nonempty := card_pos.mp (by omega)
    have h3 := hmin3 A hAF hAne
    omega
  have hFiberEq (B : Finset (Fin m)) :
      (∑ A ∈ fiber B, (3 * (2 * ((tr A).card : ℤ) - 3) + (2 * ((out A).card : ℤ) - ((m : ℤ) - 3)))) =
        ∑ T ∈ patterns B, (3 * (2 * (T.card : ℤ) - 3) + (2 * (B.card : ℤ) - ((m : ℤ) - 3))) := by
    have hcongr : (∑ A ∈ fiber B,
        (3 * (2 * ((tr A).card : ℤ) - 3) + (2 * ((out A).card : ℤ) - ((m : ℤ) - 3)))) =
      ∑ A ∈ fiber B,
        (3 * (2 * ((tr A).card : ℤ) - 3) + (2 * (B.card : ℤ) - ((m : ℤ) - 3))) := by
      apply sum_congr rfl
      intro A hA
      rw [(mem_filter.mp hA).2]
    rw [hcongr, sum_image (hInj B)]
  have hMapsTo : ∀ A ∈ F, out A ∈ U.powerset := by
    intro A _
    exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ A) (Subset.refl S))
  rw [← sum_fiberwise_of_maps_to hMapsTo]
  rw [sum_congr rfl (fun B _ => hFiberEq B)]
  have hU_ne0 : U ≠ ∅ := by
    apply nonempty_iff_ne_empty.mp
    apply card_pos.mp
    omega
  have h0_mem : (∅ : Finset (Fin m)) ∈ U.powerset := mem_powerset.mpr (empty_subset U)
  have hU_mem : U ∈ U.powerset.erase ∅ :=
    mem_erase.mpr ⟨hU_ne0, mem_powerset.mpr (Subset.refl U)⟩
  let Rest := (U.powerset.erase ∅).erase U
  have h0_not_er : (∅ : Finset (Fin m)) ∉ U.powerset.erase ∅ := notMem_erase ∅ _
  have hU_not_rest : U ∉ Rest := notMem_erase U _
  rw [← insert_erase h0_mem, sum_insert h0_not_er, ← insert_erase hU_mem, sum_insert hU_not_rest]
  -- Evaluate B = ∅
  have h0_fib_ne : (fiber ∅).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨hempty, by simp [out]⟩⟩
  have h0_top : univ ∈ patterns ∅ := hTop_of_nonempty ∅ h0_fib_ne
  have h0_e : memberBit (patterns ∅) ∅ = true := by
    apply decide_eq_true
    exact mem_image.mpr ⟨∅, mem_filter.mpr ⟨hempty, by simp [out]⟩, by ext i; simp [tr]⟩
  have h0_no (T : Trace) (hTc : 0 < T.card ∧ T.card < 3) : memberBit (patterns ∅) T = false := by
    by_contra hbt
    have hmem : T ∈ patterns ∅ := of_decide_eq_true (Bool.eq_true_of_not_eq_false hbt)
    have h3 := hmin_trace ∅ T hmem (by simp [hTc.1])
    simp at h3
    omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide +kernel
  have h02 : (0 : Fin 3) ≠ 2 := by decide +kernel
  have h12 : (1 : Fin 3) ≠ 2 := by decide +kernel
  have h0_a : memberBit (patterns ∅) {0} = false := h0_no {0} (by simp)
  have h0_b : memberBit (patterns ∅) {1} = false := h0_no {1} (by simp)
  have h0_c : memberBit (patterns ∅) {2} = false := h0_no {2} (by simp)
  have h0_ab : memberBit (patterns ∅) {0, 1} = false := h0_no {0, 1} (by simp [card_pair h01])
  have h0_ac : memberBit (patterns ∅) {0, 2} = false := h0_no {0, 2} (by simp [card_pair h02])
  have h0_bc : memberBit (patterns ∅) {1, 2} = false := h0_no {1, 2} (by simp [card_pair h12])
  -- Evaluate B = U
  have hU_fib_ne : (fiber U).Nonempty :=
    ⟨univ, mem_filter.mpr ⟨huniv, rfl⟩⟩
  have hU_top : univ ∈ patterns U := hTop_of_nonempty U hU_fib_ne
  rcases hm78 with rfl | rfl
  · -- m = 7 (u = 4)
    push_cast
    have hU4 : U.card = 4 := by omega
    have hB0_val : (∑ T ∈ patterns ∅, (3 * (2 * (T.card : ℤ) - 3) + (2 * ((∅ : Finset (Fin 7)).card : ℤ) - 4))) = -8 := by
      have hsc := score_eq_mask 4 0 (patterns ∅) h0_top
      rw [h0_e, h0_a, h0_b, h0_c, h0_ab, h0_ac, h0_bc] at hsc
      simpa [maskScore, bit] using hsc
    have hBU_val : (8 : ℤ) ≤ ∑ T ∈ patterns U, (3 * (2 * (T.card : ℤ) - 3) + (2 * (U.card : ℤ) - 4)) := by
      have hsc := score_eq_mask 4 4 (patterns U) hU_top
      have hb := (mask_bounds_four
        (memberBit (patterns U) ∅) (memberBit (patterns U) {0}) (memberBit (patterns U) {1})
        (memberBit (patterns U) {2}) (memberBit (patterns U) {0, 1})
        (memberBit (patterns U) {0, 2}) (memberBit (patterns U) {1, 2})
        (member_singleton_union (hClosed U)) (member_singleton_union (hClosed U))
        (member_singleton_union (hClosed U))).2.2.2
      rw [hU4]
      simpa using hb.trans_eq hsc.symm
    have hRest_val : (0 : ℤ) ≤ ∑ B ∈ Rest, ∑ T ∈ patterns B,
        (3 * (2 * (T.card : ℤ) - 3) + (2 * (B.card : ℤ) - 4)) := by
      apply sum_nonneg
      intro B hB
      by_cases hneB : (fiber B).Nonempty
      · have hBtop := hTop_of_nonempty B hneB
        obtain ⟨hBU_ne, hBer⟩ := mem_erase.mp hB
        obtain ⟨hB0_ne, hBpow⟩ := mem_erase.mp hBer
        have hBsub : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hBpow, hBU_ne⟩
        have hBlt : B.card < 4 := hU4 ▸ card_lt_card hBsub
        have hBpos : 0 < B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hB0_ne)
        have hb := mask_bounds_four
          (memberBit (patterns B) ∅) (memberBit (patterns B) {0}) (memberBit (patterns B) {1})
          (memberBit (patterns B) {2}) (memberBit (patterns B) {0, 1})
          (memberBit (patterns B) {0, 2}) (memberBit (patterns B) {1, 2})
          (member_singleton_union (hClosed B)) (member_singleton_union (hClosed B))
          (member_singleton_union (hClosed B))
        have hno_T (T : Trace) (hlt : T.card + B.card < 3) : memberBit (patterns B) T = false := by
          by_contra hbt
          have hmem : T ∈ patterns B := of_decide_eq_true (Bool.eq_true_of_not_eq_false hbt)
          have h3 := hmin_trace B T hmem (by omega)
          omega
        rcases (show B.card = 1 ∨ B.card = 2 ∨ B.card = 3 by omega) with hc1 | hc2 | hc3
        · have hsc := score_eq_mask 4 1 (patterns B) hBtop
          have h1 := hb.1 (hno_T ∅ (by simp [hc1])) (hno_T {0} (by simp [hc1]))
            (hno_T {1} (by simp [hc1])) (hno_T {2} (by simp [hc1]))
          rw [hc1]
          simpa using h1.trans_eq hsc.symm
        · have hsc := score_eq_mask 4 2 (patterns B) hBtop
          have h2 := hb.2.1 (hno_T ∅ (by simp [hc2]))
          rw [hc2]
          simpa using h2.trans_eq hsc.symm
        · have hsc := score_eq_mask 4 3 (patterns B) hBtop
          rw [hc3]
          simpa using hb.2.2.1.trans_eq hsc.symm
      · have hemp : patterns B = ∅ := by
          simp [patterns, not_nonempty_iff_eq_empty.mp hneB]
        simp [hemp]
    linarith
  · -- m = 8 (u = 5)
    push_cast
    have hU5 : U.card = 5 := by omega
    have hB0_val : (∑ T ∈ patterns ∅, (3 * (2 * (T.card : ℤ) - 3) + (2 * ((∅ : Finset (Fin 8)).card : ℤ) - 5))) = -10 := by
      have hsc := score_eq_mask 5 0 (patterns ∅) h0_top
      rw [h0_e, h0_a, h0_b, h0_c, h0_ab, h0_ac, h0_bc] at hsc
      simpa [maskScore, bit] using hsc
    have hBU_val : (10 : ℤ) ≤ ∑ T ∈ patterns U, (3 * (2 * (T.card : ℤ) - 3) + (2 * (U.card : ℤ) - 5)) := by
      have hsc := score_eq_mask 5 5 (patterns U) hU_top
      have hb := (mask_bounds_five
        (memberBit (patterns U) ∅) (memberBit (patterns U) {0}) (memberBit (patterns U) {1})
        (memberBit (patterns U) {2}) (memberBit (patterns U) {0, 1})
        (memberBit (patterns U) {0, 2}) (memberBit (patterns U) {1, 2})
        (member_singleton_union (hClosed U)) (member_singleton_union (hClosed U))
        (member_singleton_union (hClosed U))).2.2.2.2
      rw [hU5]
      simpa using hb.trans_eq hsc.symm
    have hRest_val : (0 : ℤ) ≤ ∑ B ∈ Rest, ∑ T ∈ patterns B,
        (3 * (2 * (T.card : ℤ) - 3) + (2 * (B.card : ℤ) - 5)) := by
      apply sum_nonneg
      intro B hB
      by_cases hneB : (fiber B).Nonempty
      · have hBtop := hTop_of_nonempty B hneB
        obtain ⟨hBU_ne, hBer⟩ := mem_erase.mp hB
        obtain ⟨hB0_ne, hBpow⟩ := mem_erase.mp hBer
        have hBsub : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hBpow, hBU_ne⟩
        have hBlt : B.card < 5 := hU5 ▸ card_lt_card hBsub
        have hBpos : 0 < B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hB0_ne)
        have hb := mask_bounds_five
          (memberBit (patterns B) ∅) (memberBit (patterns B) {0}) (memberBit (patterns B) {1})
          (memberBit (patterns B) {2}) (memberBit (patterns B) {0, 1})
          (memberBit (patterns B) {0, 2}) (memberBit (patterns B) {1, 2})
          (member_singleton_union (hClosed B)) (member_singleton_union (hClosed B))
          (member_singleton_union (hClosed B))
        have hno_T (T : Trace) (hlt : T.card + B.card < 3) : memberBit (patterns B) T = false := by
          by_contra hbt
          have hmem : T ∈ patterns B := of_decide_eq_true (Bool.eq_true_of_not_eq_false hbt)
          have h3 := hmin_trace B T hmem (by omega)
          omega
        rcases (show B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 by omega) with hc1 | hc2 | hc3 | hc4
        · have hsc := score_eq_mask 5 1 (patterns B) hBtop
          have h1 := hb.1 (hno_T ∅ (by simp [hc1])) (hno_T {0} (by simp [hc1]))
            (hno_T {1} (by simp [hc1])) (hno_T {2} (by simp [hc1]))
          rw [hc1]
          simpa using h1.trans_eq hsc.symm
        · have hsc := score_eq_mask 5 2 (patterns B) hBtop
          have h2 := hb.2.1 (hno_T ∅ (by simp [hc2]))
          rw [hc2]
          simpa using h2.trans_eq hsc.symm
        · have hsc := score_eq_mask 5 3 (patterns B) hBtop
          rw [hc3]
          simpa using hb.2.2.1.trans_eq hsc.symm
        · have hsc := score_eq_mask 5 4 (patterns B) hBtop
          rw [hc4]
          simpa using hb.2.2.2.1.trans_eq hsc.symm
      · have hemp : patterns B = ∅ := by
          simp [patterns, not_nonempty_iff_eq_empty.mp hneB]
        simp [hemp]
    linarith

lemma prove_h1 : 
    ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
      0 < m → m ≤ 8 → ∅ ∈ F → Finset.univ ∈ F →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
      ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  intro m F hm0 hm8 hempty huniv huc hmin3
  by_cases hm6 : m ≤ 6
  · exact uniform_large F hm0 (by omega : m ≤ 2 * 3) hempty huniv hmin3
  by_cases hthree : ∃ S ∈ F, S.card = 3
  · obtain ⟨S, hSF, hS3⟩ := hthree
    exact triple_case F (by omega) hempty huniv huc hmin3 S hSF hS3
  · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
      intro A hAF hAne
      have h3 := hmin3 A hAF hAne
      have hne3 : A.card ≠ 3 := fun hc => hthree ⟨A, hAF, hc⟩
      omega
    exact uniform_large F hm0 (by omega : m ≤ 2 * 4) hempty huniv hmin4

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H3.Eight

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H3.Nine

open Finset

private lemma incidence (F : Finset (Finset (Fin 9))) (w : Fin 9 → ℕ) :
    (∑ A ∈ F, ∑ i ∈ A, w i) = ∑ i : Fin 9, w i * (F.filter (i ∈ ·)).card := by
  calc
    _ = ∑ A ∈ F, ∑ i : Fin 9, if i ∈ A then w i else 0 := by simp
    _ = ∑ i : Fin 9, ∑ A ∈ F, if i ∈ A then w i else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [Nat.mul_comm]

private lemma witness (F : Finset (Finset (Fin 9))) (w : Fin 9 → ℕ)
    (hwp : 0 < ∑ i : Fin 9, w i)
    (hw : F.card * (∑ i : Fin 9, w i) ≤ 2 * (∑ A ∈ F, ∑ i ∈ A, w i)) :
    ∃ i : Fin 9, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  by_contra! hfail
  have hsum : ∑ i : Fin 9, w i * (2 * (F.filter (i ∈ ·)).card + 1) ≤
      ∑ i : Fin 9, w i * F.card :=
    sum_le_sum (fun i _ => Nat.mul_le_mul_left (w i) (hfail i))
  simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul] at hsum
  rw [incidence] at hw
  have htwice : (∑ i : Fin 9, w i * (2 * (F.filter (i ∈ ·)).card)) =
      2 * (∑ i : Fin 9, w i * (F.filter (i ∈ ·)).card) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [htwice, mul_comm (∑ i : Fin 9, w i) F.card] at hsum
  omega

private lemma min_five (F : Finset (Finset (Fin 9)))
    (hempty : ∅ ∈ F) (huniv : (univ : Finset (Fin 9)) ∈ F)
    (hmin5 : ∀ A ∈ F, A.Nonempty → 5 ≤ A.card) :
    ∃ i : Fin 9, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  have huniv_ne : (univ : Finset (Fin 9)) ≠ ∅ := by decide +kernel
  let M := (F.erase ∅).erase univ
  have hnu : (univ : Finset (Fin 9)) ∉ M := notMem_erase _ _
  have hne : (∅ : Finset (Fin 9)) ∉ M := fun h => notMem_erase ∅ F (mem_of_mem_erase h)
  have hsplit : F = insert ∅ (insert univ M) := by
    dsimp [M]
    rw [insert_erase (mem_erase.mpr ⟨huniv_ne, huniv⟩), insert_erase hempty]
  have hMsum : 5 * M.card ≤ ∑ A ∈ M, A.card := by
    have h := sum_le_sum (s := M) (f := fun _ => 5) (g := Finset.card) (fun A hA =>
      hmin5 A (mem_of_mem_erase (mem_of_mem_erase hA))
        (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_of_mem_erase hA)).1))
    simpa [Nat.mul_comm] using h
  apply witness F (fun _ => 1) (by decide +kernel)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_univ, Fintype.card_fin]
  have hn0 : (∅ : Finset (Fin 9)) ∉ insert univ M := by simp [huniv_ne.symm, hne]
  rw [hsplit, card_insert_of_notMem hn0, card_insert_of_notMem hnu,
    sum_insert hn0, sum_insert hnu]
  simp only [card_empty, card_univ, Fintype.card_fin]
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

private def inclEmb (q : ℕ) : Fin 3 ↪ Fin (3 + q) where
  toFun j := ⟨j.val, by omega⟩
  inj' a b h := Fin.ext (Fin.mk.inj h)

private lemma inclEmb_apply (q : ℕ) (j : Fin 3) :
    inclEmb q j = ⟨j.val, by omega⟩ := rfl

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

private lemma two_three_coords {p : ℕ} (S T : Finset (Fin 9))
    (hS3 : S.card = 3) (hT3 : T.card = 3) (hST : (S ∩ T).card = p) (hp : p ≤ 2) :
    ∃ e : Fin (3 + (3 - p)) ↪ Fin 9,
      univ.map e = S ∪ T ∧
      ((univ : Finset (Fin (3 + (3 - p)))).filter (fun k => k.val < 3)).map e = S ∧
      ((univ : Finset (Fin (3 + (3 - p)))).filter (fun k => k.val < p ∨ 3 ≤ k.val)).map e = T := by
  classical
  have hSD : (S \ T).card = 3 - p := by
    have h := card_inter_add_card_sdiff S T
    omega
  have hTD : (T \ S).card = 3 - p := by
    have h := card_inter_add_card_sdiff T S
    rw [inter_comm] at h
    omega
  obtain ⟨eI, heI⟩ := coordinates (S ∩ T) hST
  obtain ⟨eSD, heSD⟩ := coordinates (S \ T) hSD
  obtain ⟨eTD, heTD⟩ := coordinates (T \ S) hTD
  have hd1 : ∀ i j, eI i ≠ eSD j := by
    intro i j heq
    have h1 : eI i ∈ S ∩ T := heI ▸ mem_map_of_mem eI (mem_univ i)
    have h2 : eSD j ∈ S \ T := heSD ▸ mem_map_of_mem eSD (mem_univ j)
    rw [heq] at h1
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hp_eq : p + (3 - p) = 3 := by omega
  let e1_raw := appendEmb eI eSD hd1
  let e1 : Fin 3 ↪ Fin 9 := (Fin.castOrderIso hp_eq).symm.toEquiv.toEmbedding.trans e1_raw
  have he1_univ : (univ : Finset (Fin 3)).map e1 = S := by
    have hcast : (univ : Finset (Fin 3)).map (Fin.castOrderIso hp_eq).symm.toEquiv.toEmbedding =
        (univ : Finset (Fin (p + (3 - p)))) := by
      ext k; simp
    have hiu : (S ∩ T) ∪ (S \ T) = S := by ext x; simp; tauto
    rw [show e1 = (Fin.castOrderIso hp_eq).symm.toEquiv.toEmbedding.trans e1_raw from rfl,
      ← map_map, hcast, appendEmb_univ, heI, heSD, hiu]
  have he1_pre : ((univ : Finset (Fin 3)).filter (fun k => k.val < p)).map e1 = S ∩ T := by
    have hcast : ((univ : Finset (Fin 3)).filter (fun k => k.val < p)).map
        (Fin.castOrderIso hp_eq).symm.toEquiv.toEmbedding =
        (univ : Finset (Fin (p + (3 - p)))).filter (fun k => k.val < p) := by
      ext k
      simp only [mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; simpa using hj
      · intro hk; exact ⟨⟨k.val, by omega⟩, hk, by ext; simp⟩
    rw [show e1 = (Fin.castOrderIso hp_eq).symm.toEquiv.toEmbedding.trans e1_raw from rfl,
      ← map_map, hcast, appendEmb_left, heI]
  have hd2 : ∀ i j, e1 i ≠ eTD j := by
    intro i j heq
    have h1 : e1 i ∈ S := he1_univ ▸ mem_map_of_mem e1 (mem_univ i)
    have h2 : eTD j ∈ T \ S := heTD ▸ mem_map_of_mem eTD (mem_univ j)
    rw [heq] at h1
    exact (mem_sdiff.mp h2).2 h1
  let e := appendEmb e1 eTD hd2
  let incl3 := inclEmb (3 - p)
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [appendEmb_univ, he1_univ, heTD, union_sdiff_self_eq_union]
  · rw [appendEmb_left, he1_univ]
  · have hsplit : ((univ : Finset (Fin (3 + (3 - p)))).filter (fun k => k.val < p ∨ 3 ≤ k.val)) =
        (((univ : Finset (Fin 3)).filter (fun k => k.val < p)).map incl3) ∪
        ((univ : Finset (Fin (3 + (3 - p)))).filter (fun k => 3 ≤ k.val)) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_map]
      constructor
      · rintro (hlt | hge)
        · refine Or.inl ⟨⟨k.val, by omega⟩, hlt, ?_⟩
          dsimp only [incl3]
          rw [inclEmb_apply]
        · exact Or.inr hge
      · rintro (⟨j, hj, rfl⟩ | hge)
        · dsimp only [incl3]
          rw [inclEmb_apply]
          exact Or.inl hj
        · exact Or.inr hge
    rw [hsplit, map_union, appendEmb_right, heTD]
    have hleft_sub :
        (((univ : Finset (Fin 3)).filter (fun k => k.val < p)).map incl3).map e =
        ((univ : Finset (Fin 3)).filter (fun k => k.val < p)).map e1 := by
      rw [map_map]
      congr 1
      apply Function.Embedding.ext
      intro j
      rw [Function.Embedding.trans_apply]
      dsimp only [e, incl3]
      rw [inclEmb_apply, appendEmb_apply, dif_pos j.isLt]
    rw [hleft_sub, he1_pre]
    ext x
    simp
    tauto

private lemma slice_general {c : ℕ} (F : Finset (Finset (Fin 9))) (e : Fin c ↪ Fin 9)
    (K : Finset (Fin 9)) (closed : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (empty : ∅ ∈ F) (_fullSet : univ ∈ F)
    (minSize : ∀ X ∈ F, X.Nonempty → 3 ≤ X.card)
    (hK : K ⊆ univ \ (univ.map e)) :
    let B := univ.map e
    let X (U : Finset (Fin c)) := K ∪ U.map e
    let D := univ.filter fun U => X U ∈ F
    (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) ∧ (K = ∅ → ∅ ∈ D) ∧ (K = univ \ B → univ ∈ D) ∧
    (∀ U ∈ D, K.card + U.card = 0 ∨ 3 ≤ K.card + U.card) ∧
    (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) ∧
    (∀ U V : Finset (Fin c), (X U ∩ X V).card = K.card + (U ∩ V).card) ∧
    (∀ U : Finset (Fin c), (X U).card = K.card + U.card) ∧
    (∀ U : Finset (Fin c), X U ∩ B = U.map e) ∧
    (∀ f : Finset (Fin c) → ℤ,
      (∑ Y ∈ F.filter (fun Y => Y \ B = K), f (univ.filter (fun j : Fin c => e j ∈ Y))) =
        ∑ U ∈ D, f U) := by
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
  have out_eq (U) : X U \ B = K := by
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
  have pullX (U : Finset (Fin c)) : univ.filter (fun j : Fin c => e j ∈ X U) = U := by
    ext j
    have hnk : e j ∉ K := fun hm =>
      disjoint_left.mp dis hm (mem_map_of_mem e (mem_univ j))
    simp [X, hnk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cardX, ins, ?_⟩
  · intro U hu V hv
    apply (mem _).mpr
    have := closed (X U) ((mem U).mp hu) (X V) ((mem V).mp hv)
    simpa [X, map_union, union_assoc, union_left_comm, union_comm] using this
  · intro z; apply (mem _).mpr; simpa [X, z] using empty
  · intro z; apply (mem _).mpr
    have eq : X univ = univ := by ext i; simp [X, z]
    rwa [eq]
  · intro U hu
    by_cases h : (X U).Nonempty
    · exact Or.inr ((cardX U) ▸ minSize _ ((mem _).mp hu) h)
    · have z : X U = ∅ := not_nonempty_iff_eq_empty.mp h
      exact Or.inl (by simpa [z] using (cardX U).symm)
  · intro H hH U hu
    apply (mem _).mpr
    have := closed _ ((mem _).mp hu) _ hH
    simpa [X, map_union, union_assoc] using this
  · intro U V
    have eq : X U ∩ X V = X (U ∩ V) := by ext i; simp [X, map_inter]; tauto
    rw [eq, cardX]
  · intro f
    have eq : D.image X = F.filter (fun Y => Y \ B = K) := by
      ext Y
      constructor
      · rintro hy
        obtain ⟨U, hu, rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨(mem _).mp hu, out_eq U⟩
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
    rw [pullX U]

private lemma nonempty_full {c : ℕ} (D : Finset (Finset (Fin c))) (nonempty : D.Nonempty)
    (stable : ∀ U ∈ D, U ∪ univ ∈ D) : univ ∈ D := by
  obtain ⟨U, hu⟩ := nonempty
  simpa only [union_eq_right.mpr (subset_univ U)] using stable U hu

private lemma m9_c4_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,15] : List ℕ), v i = 1) :
    (-10 : ℤ) ≤ (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 := by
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
  have bad : (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 ≤ (-11 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 3 * hrow0 + 9 * hrow1 + 9 * hrow2 + 5 * hrow3 + 9 * hrow4 + 5 * hrow5 + 5 * hrow6 + hrow7 + 9 * hrow8 + 5 * hrow9 + 5 * hrow10 + hrow11 + 5 * hrow12 + hrow13 + hrow14 + 13 * (high 0)
  omega

private lemma m9_c4_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 15))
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
    linear_combination bad + 5 * hrow0 + 11 * hrow1 + 7 * hrow2 + 7 * hrow3 + 3 * hrow4 + 7 * hrow5 + 3 * hrow6 + 3 * hrow7 + 7 * hrow8 + 3 * hrow9 + 3 * hrow10 + 3 * hrow11 + (low 7) + (low 11) + (low 13) + (low 14)
  omega

private lemma m9_c4_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 3 + v 10 - v 11 ≤ 1 := _join 3 10
  have hrow1 : v 5 + v 6 - v 7 ≤ 1 := _join 5 6
  have hrow2 : v 9 + v 12 - v 13 ≤ 1 := _join 9 12
  have hrow3 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow4 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow5 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow6 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow7 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow8 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + hrow0 + hrow1 + hrow2 + 7 * hrow3 + 9 * hrow4 + 5 * hrow5 + 5 * hrow6 + 5 * hrow7 + 5 * hrow8 + 2 * (low 7) + 2 * (low 11) + 2 * (low 13) + 3 * (low 14)
  omega

private lemma m9_c4_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 15))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-7 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (9 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow1 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow2 : v 1 + v 8 - v 9 ≤ 1 := _join 1 8
  have hrow3 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow4 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow5 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow6 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow7 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (9 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-4 : ℤ) := by
    linear_combination bad + hrow0 + hrow1 + hrow2 + hrow3 + hrow4 + hrow5 + 9 * hrow6 + 7 * hrow7 + 5 * (low 7) + 5 * (low 11) + 5 * (low 13) + 5 * (low 14)
  omega

private lemma m9_c4_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (11 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow1 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow2 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-1 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (11 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-5 : ℤ) := by
    linear_combination bad + hrow0 + hrow1 + 11 * hrow2 + 2 * (low 3) + 3 * (low 5) + 3 * (low 6) + 7 * (low 7) + 3 * (low 9) + 3 * (low 10) + 7 * (low 11) + 2 * (low 12) + 7 * (low 13) + 7 * (low 14) + 5 * (high 0)
  omega

private lemma m9_c4_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 15))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (10 : ℤ) ≤ (-3 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (9 : ℤ) * v 7 + (1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (9 : ℤ) * v 11 + (5 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (13 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-3 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (9 : ℤ) * v 7 + (1 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (9 : ℤ) * v 11 + (5 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (13 : ℤ) * v 15 ≤ (9 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 13 * hrow0 + (low 1) + (low 2) + 5 * (low 3) + (low 4) + 5 * (low 5) + 5 * (low 6) + 9 * (low 7) + (low 8) + 5 * (low 9) + 5 * (low 10) + 9 * (low 11) + 5 * (low 12) + 9 * (low 13) + 9 * (low 14) + 3 * (high 0)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m9_c4 (k : ℕ) (hk : k ≤ 5) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize : ∀ U ∈ D, k + U.card = 0 ∨ 4 ≤ k + U.card) :
    (if k = 0 then -10 else if k = 5 then 10 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 13) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have ht : d 15 = univ := by decide +kernel
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have fixedTop (U : Finset (Fin 4)) (_ : U ∈ D) : U ∪ d 15 ∈ D := by
    rw [ht, union_eq_right.mpr (subset_univ _)]; exact full
  have fTop := indicator_force D d du fixedTop
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h; rcases h with hi | ⟨hk0, hi⟩
    · simp [v, hi ▸ full]
    · simp [v, hi ▸ zero hk0]
  have exclude (i : ℕ) (bad : 0 < k + (d i).card ∧ k + (d i).card < 4) : v i = 0 := by
    have hn : d i ∉ D := fun h => by have := minSize _ h; omega
    simp [v, hn]
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 16).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 13) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ), 0 < 0 + (d i).card ∧ 0 + (d i).card < 4 := by decide +kernel
    have cert := m9_c4_layer_0 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-10 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((-1 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((-1 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((-1 : ℤ) * v 13 + ((-1 : ℤ) * v 14 + ((3 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12] : List ℕ), 0 < 1 + (d i).card ∧ 1 + (d i).card < 4 := by decide +kernel
    have cert := m9_c4_layer_1 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((5 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 0 < 2 + (d i).card ∧ 2 + (d i).card < 4 := by decide +kernel
    have cert := m9_c4_layer_2 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((7 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 0 < 3 + (d i).card ∧ 3 + (d i).card < 4 := by decide +kernel
    have cert := m9_c4_layer_3 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((9 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m9_c4_layer_4 v bit join fTop (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-1 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((3 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((3 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((7 : ℤ) * v 14 + ((11 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m9_c4_layer_5 v bit join fTop (fun i hi => stable i (hfx i hi))
    change (10 : ℤ) ≤ ((-3 : ℤ) * v 0 + ((1 : ℤ) * v 1 + ((1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((9 : ℤ) * v 7 + ((1 : ℤ) * v 8 + ((5 : ℤ) * v 9 + ((5 : ℤ) * v 10 + ((9 : ℤ) * v 11 + ((5 : ℤ) * v 12 + ((9 : ℤ) * v 13 + ((9 : ℤ) * v 14 + ((13 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m9_u3_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7] : List ℕ), v i = 1) :
    (-12 : ℤ) ≤ (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 := by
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
  have bad : (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 ≤ (-13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 3 * hrow0 + 9 * hrow1 + 9 * hrow2 + 3 * hrow3 + 9 * hrow4 + 3 * hrow5 + 3 * hrow6 + 15 * (high 0)
  omega

private lemma m9_u3_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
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

private lemma m9_u3_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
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
    linear_combination bad + 7 * hrow0 + 11 * hrow1 + 5 * hrow2 + 5 * hrow3 + 5 * hrow4 + (low 3) + (low 5) + (low 6)
  omega

private lemma m9_u3_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow1 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow2 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow3 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow4 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (9 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination 2 * bad + 3 * hrow0 + 3 * hrow1 + 3 * hrow2 + 18 * hrow3 + 18 * hrow4 + 3 * (low 3) + 3 * (low 5) + 3 * (low 6)
  omega

private lemma m9_u3_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow1 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow2 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow3 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-1 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (11 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination 2 * bad + hrow0 + hrow1 + hrow2 + 22 * hrow3 + 9 * (low 3) + 9 * (low 5) + 9 * (low 6) + 14 * (high 0)
  omega

private lemma m9_u3_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (1 : ℤ) * v 1 + (1 : ℤ) * v 2 + (7 : ℤ) * v 3 + (1 : ℤ) * v 4 + (7 : ℤ) * v 5 + (7 : ℤ) * v 6 + (13 : ℤ) * v 7 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-9 : ℤ) := by
    linear_combination bad + 13 * hrow0 + (low 1) + (low 2) + 7 * (low 3) + (low 4) + 7 * (low 5) + 7 * (low 6) + 5 * (high 0)
  omega

private lemma m9_u3_layer_6 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_fixed : ∀ i ∈ ([7] : List ℕ), v i = 1) :
    (12 : ℤ) ≤ (-3 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (9 : ℤ) * v 3 + (3 : ℤ) * v 4 + (9 : ℤ) * v 5 + (9 : ℤ) * v 6 + (15 : ℤ) * v 7 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-3 : ℤ) * v 0 + (3 : ℤ) * v 1 + (3 : ℤ) * v 2 + (9 : ℤ) * v 3 + (3 : ℤ) * v 4 + (9 : ℤ) * v 5 + (9 : ℤ) * v 6 + (15 : ℤ) * v 7 ≤ (11 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 15 * hrow0 + 3 * (low 1) + 3 * (low 2) + 9 * (low 3) + 3 * (low 4) + 9 * (low 5) + 9 * (low 6) + 3 * (high 0)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m9_u3 (k : ℕ) (hk : k ≤ 6) (D : Finset (Finset (Fin 3)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize : ∀ U ∈ D, k + U.card = 0 ∨ 3 ≤ k + U.card)
    (only3 : ∀ U ∈ D, k + U.card = 3 → k = 0 ∧ U = univ) :
    (if k = 0 then -12 else if k = 6 then 12 else 0 : ℤ) ≤
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (k : ℤ) - 15) := by
  let d (i : ℕ) : Finset (Fin 3) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 3
  have ht : d 7 = univ := by decide +kernel
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have fixedTop (U : Finset (Fin 3)) (_ : U ∈ D) : U ∪ d 7 ∈ D := by
    rw [ht, union_eq_right.mpr (subset_univ _)]; exact full
  have fTop := indicator_force D d du fixedTop
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ d i = ∅) → v i = 1 := by
    intro i h; rcases h with hi | ⟨hk0, hi⟩
    · simp [v, hi ▸ full]
    · simp [v, hi ▸ zero hk0]
  have exclude (i : ℕ)
      (bad : (0 < k + (d i).card ∧ k + (d i).card < 3) ∨
             (k + (d i).card = 3 ∧ ¬(k = 0 ∧ d i = univ))) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      rcases bad with hlt | ⟨h3, hnot⟩
      · have := minSize _ h; omega
      · exact hnot (only3 _ h h3)
    simp [v, hn]
  have all : ((List.range 8).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 8).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 8).map (fun i => (6 * ((d i).card : ℤ) + 2 * (k : ℤ) - 15) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7] : List ℕ), d i = univ ∨ (0 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6] : List ℕ), (0 < 0 + (d i).card ∧ 0 + (d i).card < 3) ∨ (0 + (d i).card = 3 ∧ ¬(0 = 0 ∧ d i = univ)) := by decide +kernel
    have cert := m9_u3_layer_0 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-12 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((3 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (1 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6] : List ℕ), (0 < 1 + (d i).card ∧ 1 + (d i).card < 3) ∨ (1 + (d i).card = 3 ∧ ¬(1 = 0 ∧ d i = univ)) := by decide +kernel
    have cert := m9_u3_layer_1 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (2 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4] : List ℕ), (0 < 2 + (d i).card ∧ 2 + (d i).card < 3) ∨ (2 + (d i).card = 3 ∧ ¬(2 = 0 ∧ d i = univ)) := by decide +kernel
    have cert := m9_u3_layer_2 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((7 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (3 = 0 ∧ d i = ∅) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), (0 < 3 + (d i).card ∧ 3 + (d i).card < 3) ∨ (3 + (d i).card = 3 ∧ ¬(3 = 0 ∧ d i = univ)) := by decide +kernel
    have cert := m9_u3_layer_3 v bit join fTop (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((9 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (4 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m9_u3_layer_4 v bit join fTop (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((-1 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((11 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (5 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m9_u3_layer_5 v bit join fTop (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((1 : ℤ) * v 1 + ((1 : ℤ) * v 2 + ((7 : ℤ) * v 3 + ((1 : ℤ) * v 4 + ((7 : ℤ) * v 5 + ((7 : ℤ) * v 6 + ((13 : ℤ) * v 7 + 0))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([7] : List ℕ), d i = univ ∨ (6 = 0 ∧ d i = ∅) := by decide +kernel
    have cert := m9_u3_layer_6 v bit join fTop (fun i hi => stable i (hfx i hi))
    change (12 : ℤ) ≤ ((-3 : ℤ) * v 0 + ((3 : ℤ) * v 1 + ((3 : ℤ) * v 2 + ((9 : ℤ) * v 3 + ((3 : ℤ) * v 4 + ((9 : ℤ) * v 5 + ((9 : ℤ) * v 6 + ((15 : ℤ) * v 7 + 0))))))))
    linarith only [cert]

private lemma m9_m2_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 11))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,11,15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-21 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-15 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-15 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (11 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 7 ≤ -1 := neg_le_neg (_fixed 7 (by decide +kernel)).ge
  have hrow1 : -v 11 ≤ -1 := neg_le_neg (_fixed 11 (by decide +kernel)).ge
  have hrow2 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow3 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow4 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow5 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow6 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow7 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow8 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow9 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow10 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow11 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow12 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-21 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-15 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-15 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-9 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (11 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 5 * hrow0 + 5 * hrow1 + 11 * hrow2 + 11 * hrow3 + 11 * hrow4 + hrow5 + 15 * hrow6 + 5 * hrow7 + 5 * hrow8 + 15 * hrow9 + 5 * hrow10 + 5 * hrow11 + 9 * hrow12 + (low 13) + (low 14) + 21 * (high 0)
  omega

private lemma m9_m2_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 11))
    (_small : ∀ i ∈ ([0,1,2,4,8] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-19 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (13 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 6 + v 12 - v 14 ≤ 1 := _join 6 12
  have hrow1 : v 9 + v 12 - v 13 ≤ 1 := _join 9 12
  have hrow2 : v 5 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 5)
  have hrow3 : v 10 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 10)
  have hrow4 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow5 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow6 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow7 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow8 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow9 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-19 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-13 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-13 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (7 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (13 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-7 : ℤ) := by
    linear_combination bad + 3 * hrow0 + 3 * hrow1 + 3 * hrow2 + 3 * hrow3 + 13 * hrow4 + 19 * hrow5 + 9 * hrow6 + 9 * hrow7 + 13 * hrow8 + 13 * hrow9 + (low 3) + 4 * (low 7) + 4 * (low 11) + (high 12)
  omega

private lemma m9_m2_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 11))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-17 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (9 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (15 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow1 : v 1 + v 12 - v 13 ≤ 1 := _join 1 12
  have hrow2 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow3 : v 2 + v 12 - v 14 ≤ 1 := _join 2 12
  have hrow4 : v 4 + v 9 - v 13 ≤ 1 := _join 4 9
  have hrow5 : v 4 + v 10 - v 14 ≤ 1 := _join 4 10
  have hrow6 : v 5 + v 8 - v 13 ≤ 1 := _join 5 8
  have hrow7 : v 6 + v 8 - v 14 ≤ 1 := _join 6 8
  have hrow8 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 1)
  have hrow9 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 4)
  have hrow10 : v 2 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 2)
  have hrow11 : v 8 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 8)
  have hrow12 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  have hrow13 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-17 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (9 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (9 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (5 : ℤ) * v 13 + (5 : ℤ) * v 14 + (15 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-2 : ℤ) := by
    linear_combination bad + 3 * hrow0 + 3 * hrow1 + hrow2 + 2 * hrow3 + hrow4 + 2 * hrow5 + hrow6 + hrow7 + hrow8 + 8 * hrow9 + hrow10 + 8 * hrow11 + 15 * hrow12 + 17 * hrow13
  omega

private lemma m9_m2_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 11))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-15 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (11 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (17 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow1 : v 1 + v 12 - v 13 ≤ 1 := _join 1 12
  have hrow2 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow3 : v 2 + v 8 - v 10 ≤ 1 := _join 2 8
  have hrow4 : v 2 + v 12 - v 14 ≤ 1 := _join 2 12
  have hrow5 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow6 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 0)
  have hrow7 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 4)
  have hrow8 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 0)
  have hrow9 : v 8 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 8)
  have hrow10 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-15 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (1 : ℤ) * v 5 + (1 : ℤ) * v 6 + (11 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (1 : ℤ) * v 9 + (1 : ℤ) * v 10 + (11 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (7 : ℤ) * v 13 + (7 : ℤ) * v 14 + (17 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-4 : ℤ) := by
    linear_combination bad + hrow0 + 4 * hrow1 + hrow2 + hrow3 + 3 * hrow4 + 4 * hrow5 + 8 * hrow6 + 3 * hrow7 + 7 * hrow8 + 4 * hrow9 + 17 * hrow10 + 5 * (low 3) + (low 9) + 3 * (low 13) + 4 * (low 14)
  omega

private lemma m9_m2_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 11))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (7 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (13 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (13 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (19 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 4 - v 5 ≤ 1 := _join 1 4
  have hrow1 : v 2 + v 12 - v 14 ≤ 1 := _join 2 12
  have hrow2 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 0)
  have hrow3 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 4)
  have hrow4 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 0)
  have hrow5 : v 2 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 2)
  have hrow6 : v 8 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 8)
  have hrow7 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-13 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (7 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (3 : ℤ) * v 5 + (3 : ℤ) * v 6 + (13 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (3 : ℤ) * v 9 + (3 : ℤ) * v 10 + (13 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (9 : ℤ) * v 13 + (9 : ℤ) * v 14 + (19 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-16 : ℤ) := by
    linear_combination bad + 3 * hrow0 + hrow1 + 9 * hrow2 + 4 * hrow3 + 4 * hrow4 + 2 * hrow5 + 7 * hrow6 + 19 * hrow7 + 7 * (low 3) + 3 * (low 6) + 3 * (low 9) + 3 * (low 10) + 9 * (low 13) + 8 * (low 14)
  omega

private lemma m9_m2_layer_5 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 11))
    (_fixed : ∀ i ∈ ([15] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (9 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (15 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (15 : ℤ) * v 11 + (1 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (21 : ℤ) * v 15 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 0)
  have hrow1 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 1)
  have hrow2 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 4)
  have hrow3 : v 0 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 0)
  have hrow4 : v 2 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 2)
  have hrow5 : v 8 - v 11 ≤ 0 := sub_nonpos.mpr (_gen1 8)
  have hrow6 : -v 15 ≤ -1 := neg_le_neg (_fixed 15 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-1 : ℤ) * v 2 + (9 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (5 : ℤ) * v 5 + (5 : ℤ) * v 6 + (15 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (5 : ℤ) * v 9 + (5 : ℤ) * v 10 + (15 : ℤ) * v 11 + (1 : ℤ) * v 12 + (11 : ℤ) * v 13 + (11 : ℤ) * v 14 + (21 : ℤ) * v 15 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-22 : ℤ) := by
    linear_combination bad + 2 * hrow0 + hrow1 + 5 * hrow2 + 9 * hrow3 + hrow4 + 5 * hrow5 + 21 * hrow6 + 9 * (low 3) + 5 * (low 5) + 5 * (low 6) + 7 * (low 7) + 5 * (low 9) + 5 * (low 10) + (low 12) + 11 * (low 13) + 11 * (low 14)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma fiber_m9_m2 (k : ℕ) (hk : k ≤ 5) (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize : ∀ U ∈ D, k + U.card = 0 ∨ 3 ≤ k + U.card)
    (fixS : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) ∈ D)
    (fixT : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (11 : ℕ).testBit a.val)) ∈ D) :
    (0 : ℤ) ≤ ∑ U ∈ D,
      (2 * ((k : ℤ) + (U.card : ℤ) +
        2 * ((U ∩ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val))).card : ℤ) +
        2 * ((U ∩ (univ.filter (fun a : Fin 4 => (11 : ℕ).testBit a.val))).card : ℤ)) - 21) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have fS := indicator_force D d du fixS
  have fT := indicator_force D d du fixT
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 11)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi | hi | hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
      · rw [hi]; simpa using fixS ∅ (zero hk0)
      · rw [hi]; simpa using fixT ∅ (zero hk0)
    simp [v, hD]
  have exclude (i : ℕ) (bad : 0 < k + (d i).card ∧ k + (d i).card < 3) : v i = 0 := by
    have hn : d i ∉ D := fun h => by have := minSize _ h; omega
    simp [v, hn]
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 16).map (fun i =>
    (2 * ((k : ℤ) + ((d i).card : ℤ) + 2 * (((d i) ∩ d 7).card : ℤ) + 2 * (((d i) ∩ d 11).card : ℤ)) - 21) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,11,15] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 11)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,12] : List ℕ), 0 < 0 + (d i).card ∧ 0 + (d i).card < 3 := by decide +kernel
    have cert := m9_m2_layer_0 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-21 : ℤ) * v 0 + ((-11 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-15 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-15 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((-9 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((11 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 11)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8] : List ℕ), 0 < 1 + (d i).card ∧ 1 + (d i).card < 3 := by decide +kernel
    have cert := m9_m2_layer_1 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-19 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-13 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-13 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((-7 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((13 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 11)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), 0 < 2 + (d i).card ∧ 2 + (d i).card < 3 := by decide +kernel
    have cert := m9_m2_layer_2 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-17 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((9 : ℤ) * v 7 + ((-11 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((9 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((15 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 11)) := by decide +kernel
    have cert := m9_m2_layer_3 v bit join fS fT (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((5 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((11 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((11 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((7 : ℤ) * v 14 + ((17 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 11)) := by decide +kernel
    have cert := m9_m2_layer_4 v bit join fS fT (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((7 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((3 : ℤ) * v 6 + ((13 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((3 : ℤ) * v 10 + ((13 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((9 : ℤ) * v 13 + ((9 : ℤ) * v 14 + ((19 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([15] : List ℕ), d i = univ ∨ (5 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 11)) := by decide +kernel
    have cert := m9_m2_layer_5 v bit join fS fT (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-1 : ℤ) * v 2 + ((9 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((5 : ℤ) * v 5 + ((5 : ℤ) * v 6 + ((15 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((5 : ℤ) * v 9 + ((5 : ℤ) * v 10 + ((15 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((11 : ℤ) * v 13 + ((11 : ℤ) * v 14 + ((21 : ℤ) * v 15 + 0))))))))))))))))
    linarith only [cert]

private lemma m9_m1_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 25))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,26,28] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,25,31] : List ℕ), v i = 1) :
    (-10 : ℤ) ≤ (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (3 : ℤ) * v 29 + (1 : ℤ) * v 30 + (7 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow9 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow10 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow13 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  have hrow14 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow15 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow16 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow17 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow18 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow19 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow20 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow21 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow22 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow23 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-15 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (3 : ℤ) * v 29 + (1 : ℤ) * v 30 + (7 : ℤ) * v 31 ≤ (-11 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 7 * hrow0 + 9 * hrow1 + 11 * hrow2 + 5 * hrow3 + 11 * hrow4 + 5 * hrow5 + 7 * hrow6 + 11 * hrow7 + 5 * hrow8 + 7 * hrow9 + hrow10 + 7 * hrow11 + hrow12 + 3 * hrow13 + 11 * hrow14 + 5 * hrow15 + 7 * hrow16 + hrow17 + 7 * hrow18 + hrow19 + 3 * hrow20 + 7 * hrow21 + 3 * hrow22 + 3 * hrow23 + 3 * (low 15) + 3 * (low 23) + 3 * (low 27) + 3 * (low 29) + (low 30) + 15 * (high 0) + (high 7) + (high 25)
  omega

private lemma m9_m1_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 25))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,16,17,24] : List ℕ), v i = 0)
    (_apart : ∀ i j, (i, j) ∈ ([(10,12),(10,18),(12,20),(18,20)] : List (ℕ × ℕ)) → v i + v j ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (3 : ℤ) * v 30 + (9 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 12 + v 18 - v 30 ≤ 1 := _join 12 18
  have hrow1 : v 14 + v 20 - v 30 ≤ 1 := _join 14 20
  have hrow2 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 10)
  have hrow3 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 20)
  have hrow4 : v 22 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 22)
  have hrow5 : v 12 - v 29 ≤ 0 := sub_nonpos.mpr (_gen1 12)
  have hrow6 : v 18 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 18)
  have hrow7 : v 26 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 26)
  have hrow8 : v 28 - v 29 ≤ 0 := sub_nonpos.mpr (_gen1 28)
  have hrow9 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow10 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow11 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow12 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow13 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow14 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow15 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow16 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow17 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow18 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow19 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow20 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow21 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-13 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (3 : ℤ) * v 30 + (9 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-8 : ℤ) := by
    linear_combination bad + hrow0 + hrow1 + 5 * hrow2 + 4 * hrow3 + hrow4 + 4 * hrow5 + 4 * hrow6 + hrow7 + hrow8 + 9 * hrow9 + 13 * hrow10 + 7 * hrow11 + 9 * hrow12 + 3 * hrow13 + 9 * hrow14 + 3 * hrow15 + 5 * hrow16 + 9 * hrow17 + 3 * hrow18 + 9 * hrow19 + 3 * hrow20 + 5 * hrow21 + (low 7) + (low 11) + (low 13) + (low 19) + (low 21) + (low 25) + (low 30)
  omega

private lemma m9_m1_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 25))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_apart : ∀ i j, (i, j) ∈ ([(1,2),(1,4),(1,8),(1,16),(2,4),(2,8),(2,16),(4,8),(4,16),(8,16)] : List (ℕ × ℕ)) → v i + v j ≤ 1)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (1 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (3 : ℤ) * v 21 + (1 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (3 : ℤ) * v 25 + (1 : ℤ) * v 26 + (7 : ℤ) * v 27 + (1 : ℤ) * v 28 + (7 : ℤ) * v 29 + (5 : ℤ) * v 30 + (11 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 4 + v 18 - v 22 ≤ 1 := _join 4 18
  have hrow1 : v 4 + v 24 - v 28 ≤ 1 := _join 4 24
  have hrow2 : v 5 + v 9 - v 13 ≤ 1 := _join 5 9
  have hrow3 : v 6 + v 12 - v 14 ≤ 1 := _join 6 12
  have hrow4 : v 6 + v 24 - v 30 ≤ 1 := _join 6 24
  have hrow5 : v 18 + v 24 - v 26 ≤ 1 := _join 18 24
  have hrow6 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 1)
  have hrow7 : v 2 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 2)
  have hrow8 : v 6 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 6)
  have hrow9 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 8)
  have hrow10 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 10)
  have hrow11 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 16)
  have hrow12 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 17)
  have hrow13 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 18)
  have hrow14 : v 1 - v 25 ≤ 0 := sub_nonpos.mpr (_gen1 1)
  have hrow15 : v 2 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 2)
  have hrow16 : v 3 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 3)
  have hrow17 : v 4 - v 29 ≤ 0 := sub_nonpos.mpr (_gen1 4)
  have hrow18 : v 12 - v 29 ≤ 0 := sub_nonpos.mpr (_gen1 12)
  have hrow19 : v 18 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 18)
  have hrow20 : v 20 - v 29 ≤ 0 := sub_nonpos.mpr (_gen1 20)
  have hrow21 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow22 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow23 : v 1 + v 16 ≤ 1 := _apart 1 16 (by decide +kernel)
  have hrow24 : v 4 + v 8 ≤ 1 := _apart 4 8 (by decide +kernel)
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (3 : ℤ) * v 13 + (1 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (3 : ℤ) * v 21 + (1 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (3 : ℤ) * v 25 + (1 : ℤ) * v 26 + (7 : ℤ) * v 27 + (1 : ℤ) * v 28 + (7 : ℤ) * v 29 + (5 : ℤ) * v 30 + (11 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-3 : ℤ) := by
    linear_combination 2 * bad + 2 * hrow0 + 2 * hrow1 + 2 * hrow2 + 2 * hrow3 + 2 * hrow4 + 2 * hrow5 + hrow6 + 3 * hrow7 + 2 * hrow8 + 8 * hrow9 + 6 * hrow10 + 11 * hrow11 + 2 * hrow12 + hrow13 + 6 * hrow14 + 11 * hrow15 + 2 * hrow16 + 4 * hrow17 + 4 * hrow18 + hrow19 + 6 * hrow20 + 22 * hrow21 + 22 * hrow22 + 3 * hrow23 + 6 * hrow24 + 6 * (low 11) + 4 * (low 13) + 6 * (low 19) + 6 * (low 21) + 8 * (low 30)
  omega

private lemma m9_m1_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 25))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (5 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (5 : ℤ) * v 21 + (3 : ℤ) * v 22 + (9 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (5 : ℤ) * v 25 + (3 : ℤ) * v 26 + (9 : ℤ) * v 27 + (3 : ℤ) * v 28 + (9 : ℤ) * v 29 + (7 : ℤ) * v 30 + (13 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 + v 16 - v 17 ≤ 1 := _join 1 16
  have hrow1 : v 1 + v 20 - v 21 ≤ 1 := _join 1 20
  have hrow2 : v 6 + v 24 - v 30 ≤ 1 := _join 6 24
  have hrow3 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 0)
  have hrow4 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 1)
  have hrow5 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 8)
  have hrow6 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 12)
  have hrow7 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 16)
  have hrow8 : v 0 - v 25 ≤ 0 := sub_nonpos.mpr (_gen1 0)
  have hrow9 : v 2 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 2)
  have hrow10 : v 4 - v 29 ≤ 0 := sub_nonpos.mpr (_gen1 4)
  have hrow11 : v 10 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 10)
  have hrow12 : v 18 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 18)
  have hrow13 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (5 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (5 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (5 : ℤ) * v 13 + (3 : ℤ) * v 14 + (9 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (5 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (5 : ℤ) * v 21 + (3 : ℤ) * v 22 + (9 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (5 : ℤ) * v 25 + (3 : ℤ) * v 26 + (9 : ℤ) * v 27 + (3 : ℤ) * v 28 + (9 : ℤ) * v 29 + (7 : ℤ) * v 30 + (13 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-11 : ℤ) := by
    linear_combination bad + hrow0 + hrow1 + hrow2 + 4 * hrow3 + hrow4 + 5 * hrow5 + hrow6 + 4 * hrow7 + 5 * hrow8 + 5 * hrow9 + 5 * hrow10 + hrow11 + hrow12 + 13 * hrow13 + (low 3) + (low 5) + (low 9) + 5 * (low 11) + 5 * (low 13) + 3 * (low 14) + 3 * (low 15) + 5 * (low 19) + 4 * (low 21) + 3 * (low 22) + 5 * (low 23) + 3 * (low 26) + 2 * (low 27) + 3 * (low 28) + 4 * (low 29) + 6 * (low 30)
  omega

private lemma m9_m1_layer_4 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 25))
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (10 : ℤ) ≤ (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (3 : ℤ) * v 17 + (1 : ℤ) * v 18 + (7 : ℤ) * v 19 + (1 : ℤ) * v 20 + (7 : ℤ) * v 21 + (5 : ℤ) * v 22 + (11 : ℤ) * v 23 + (1 : ℤ) * v 24 + (7 : ℤ) * v 25 + (5 : ℤ) * v 26 + (11 : ℤ) * v 27 + (5 : ℤ) * v 28 + (11 : ℤ) * v 29 + (9 : ℤ) * v 30 + (15 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 1 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 1)
  have hrow1 : v 4 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 4)
  have hrow2 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 8)
  have hrow3 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 16)
  have hrow4 : v 0 - v 25 ≤ 0 := sub_nonpos.mpr (_gen1 0)
  have hrow5 : v 2 - v 27 ≤ 0 := sub_nonpos.mpr (_gen1 2)
  have hrow6 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-7 : ℤ) * v 0 + (-1 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (3 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (3 : ℤ) * v 5 + (1 : ℤ) * v 6 + (7 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (3 : ℤ) * v 9 + (1 : ℤ) * v 10 + (7 : ℤ) * v 11 + (1 : ℤ) * v 12 + (7 : ℤ) * v 13 + (5 : ℤ) * v 14 + (11 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (3 : ℤ) * v 17 + (1 : ℤ) * v 18 + (7 : ℤ) * v 19 + (1 : ℤ) * v 20 + (7 : ℤ) * v 21 + (5 : ℤ) * v 22 + (11 : ℤ) * v 23 + (1 : ℤ) * v 24 + (7 : ℤ) * v 25 + (5 : ℤ) * v 26 + (11 : ℤ) * v 27 + (5 : ℤ) * v 28 + (11 : ℤ) * v 29 + (9 : ℤ) * v 30 + (15 : ℤ) * v 31 ≤ (9 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-6 : ℤ) := by
    linear_combination bad + hrow0 + 3 * hrow1 + 3 * hrow2 + 3 * hrow3 + 7 * hrow4 + 3 * hrow5 + 15 * hrow6 + 3 * (low 3) + 3 * (low 5) + (low 6) + 3 * (low 7) + 3 * (low 9) + (low 10) + 7 * (low 11) + (low 12) + 7 * (low 13) + 5 * (low 14) + 8 * (low 15) + 3 * (low 17) + (low 18) + 7 * (low 19) + (low 20) + 7 * (low 21) + 5 * (low 22) + 8 * (low 23) + (low 24) + 5 * (low 26) + 8 * (low 27) + 5 * (low 28) + 11 * (low 29) + 9 * (low 30)
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private lemma fiber_m9_m1 (k : ℕ) (hk : k ≤ 4) (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize : ∀ U ∈ D, k + U.card = 0 ∨ 3 ≤ k + U.card)
    (fixS : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (fixT : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val)) ∈ D)
    (noMeetS : ∀ U ∈ D, k + U.card = 3 →
      (U ∩ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val))).card ≠ 2)
    (noMeetT : ∀ U ∈ D, k + U.card = 3 →
      (U ∩ (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val))).card ≠ 2)
    (noMeetPair : ∀ U ∈ D, ∀ V ∈ D, k + U.card = 3 → k + V.card = 3 → k + (U ∩ V).card ≠ 2) :
    (if k = 0 then -10 else if k = 4 then 10 else 0 : ℤ) ≤ ∑ U ∈ D,
      (2 * ((k : ℤ) + (U.card : ℤ) +
        ((U ∩ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val))).card : ℤ) +
        ((U ∩ (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val))).card : ℤ)) - 15) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have fS := indicator_force D d du fixS
  have fT := indicator_force D d du fixT
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 25)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi | hi | hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
      · rw [hi]; simpa using fixS ∅ (zero hk0)
      · rw [hi]; simpa using fixT ∅ (zero hk0)
    simp [v, hD]
  have exclude (i : ℕ)
      (bad : (0 < k + (d i).card ∧ k + (d i).card < 3) ∨
             (k + (d i).card = 3 ∧ (((d i) ∩ d 7).card = 2 ∨ ((d i) ∩ d 25).card = 2))) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      rcases bad with hlt | ⟨h3, hS | hT⟩
      · have := minSize _ h; omega
      · exact noMeetS _ h h3 hS
      · exact noMeetT _ h h3 hT
    simp [v, hn]
  have separate (i j : ℕ) (h : k + (d i).card = 3 ∧ k + (d j).card = 3 ∧ k + ((d i) ∩ (d j)).card = 2) :
      v i + v j ≤ 1 := by
    by_cases h1 : d i ∈ D <;> by_cases h2 : d j ∈ D
    · exact (noMeetPair _ h1 _ h2 h.1 h.2.1 h.2.2).elim
    all_goals simp [v, h1, h2]
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 32).map (fun i =>
    (2 * ((k : ℤ) + ((d i).card : ℤ) + (((d i) ∩ d 7).card : ℤ) + (((d i) ∩ d 25).card : ℤ)) - 15) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,25,31] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 25)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,26,28] : List ℕ), (0 < 0 + (d i).card ∧ 0 + (d i).card < 3) ∨ (0 + (d i).card = 3 ∧ (((d i) ∩ d 7).card = 2 ∨ ((d i) ∩ d 25).card = 2)) := by decide +kernel
    have cert := m9_m1_layer_0 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-10 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-7 : ℤ) * v 6 + ((-1 : ℤ) * v 7 + ((-11 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-7 : ℤ) * v 10 + ((-1 : ℤ) * v 11 + ((-7 : ℤ) * v 12 + ((-1 : ℤ) * v 13 + ((-3 : ℤ) * v 14 + ((3 : ℤ) * v 15 + ((-11 : ℤ) * v 16 + ((-5 : ℤ) * v 17 + ((-7 : ℤ) * v 18 + ((-1 : ℤ) * v 19 + ((-7 : ℤ) * v 20 + ((-1 : ℤ) * v 21 + ((-3 : ℤ) * v 22 + ((3 : ℤ) * v 23 + ((-7 : ℤ) * v 24 + ((-1 : ℤ) * v 25 + ((-3 : ℤ) * v 26 + ((3 : ℤ) * v 27 + ((-3 : ℤ) * v 28 + ((3 : ℤ) * v 29 + ((1 : ℤ) * v 30 + ((7 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 25)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,16,17,24] : List ℕ), (0 < 1 + (d i).card ∧ 1 + (d i).card < 3) ∨ (1 + (d i).card = 3 ∧ (((d i) ∩ d 7).card = 2 ∨ ((d i) ∩ d 25).card = 2)) := by decide +kernel
    have hap : ∀ u ∈ ([(10,12),(10,18),(12,20),(18,20)] : List (ℕ × ℕ)), 1 + (d u.1).card = 3 ∧ 1 + (d u.2).card = 3 ∧ 1 + ((d u.1) ∩ (d u.2)).card = 2 := by decide +kernel
    have cert := m9_m1_layer_1 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i j hij => separate i j (hap (i, j) hij)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((-1 : ℤ) * v 14 + ((5 : ℤ) * v 15 + ((-9 : ℤ) * v 16 + ((-3 : ℤ) * v 17 + ((-5 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-5 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((-1 : ℤ) * v 22 + ((5 : ℤ) * v 23 + ((-5 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((-1 : ℤ) * v 26 + ((5 : ℤ) * v 27 + ((-1 : ℤ) * v 28 + ((5 : ℤ) * v 29 + ((3 : ℤ) * v 30 + ((9 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 25)) := by decide +kernel
    have hsm : ∀ i ∈ ([0] : List ℕ), (0 < 2 + (d i).card ∧ 2 + (d i).card < 3) ∨ (2 + (d i).card = 3 ∧ (((d i) ∩ d 7).card = 2 ∨ ((d i) ∩ d 25).card = 2)) := by decide +kernel
    have hap : ∀ u ∈ ([(1,2),(1,4),(1,8),(1,16),(2,4),(2,8),(2,16),(4,8),(4,16),(8,16)] : List (ℕ × ℕ)), 2 + (d u.1).card = 3 ∧ 2 + (d u.2).card = 3 ∧ 2 + ((d u.1) ∩ (d u.2)).card = 2 := by decide +kernel
    have cert := m9_m1_layer_2 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i j hij => separate i j (hap (i, j) hij)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((7 : ℤ) * v 15 + ((-7 : ℤ) * v 16 + ((-1 : ℤ) * v 17 + ((-3 : ℤ) * v 18 + ((3 : ℤ) * v 19 + ((-3 : ℤ) * v 20 + ((3 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((7 : ℤ) * v 23 + ((-3 : ℤ) * v 24 + ((3 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((7 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((7 : ℤ) * v 29 + ((5 : ℤ) * v 30 + ((11 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 25)) := by decide +kernel
    have cert := m9_m1_layer_3 v bit join fS fT (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((5 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((5 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((5 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((9 : ℤ) * v 15 + ((-5 : ℤ) * v 16 + ((1 : ℤ) * v 17 + ((-1 : ℤ) * v 18 + ((5 : ℤ) * v 19 + ((-1 : ℤ) * v 20 + ((5 : ℤ) * v 21 + ((3 : ℤ) * v 22 + ((9 : ℤ) * v 23 + ((-1 : ℤ) * v 24 + ((5 : ℤ) * v 25 + ((3 : ℤ) * v 26 + ((9 : ℤ) * v 27 + ((3 : ℤ) * v 28 + ((9 : ℤ) * v 29 + ((7 : ℤ) * v 30 + ((13 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([31] : List ℕ), d i = univ ∨ (4 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 25)) := by decide +kernel
    have cert := m9_m1_layer_4 v bit join fS fT (fun i hi => stable i (hfx i hi))
    change (10 : ℤ) ≤ ((-7 : ℤ) * v 0 + ((-1 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((3 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((3 : ℤ) * v 5 + ((1 : ℤ) * v 6 + ((7 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((3 : ℤ) * v 9 + ((1 : ℤ) * v 10 + ((7 : ℤ) * v 11 + ((1 : ℤ) * v 12 + ((7 : ℤ) * v 13 + ((5 : ℤ) * v 14 + ((11 : ℤ) * v 15 + ((-3 : ℤ) * v 16 + ((3 : ℤ) * v 17 + ((1 : ℤ) * v 18 + ((7 : ℤ) * v 19 + ((1 : ℤ) * v 20 + ((7 : ℤ) * v 21 + ((5 : ℤ) * v 22 + ((11 : ℤ) * v 23 + ((1 : ℤ) * v 24 + ((7 : ℤ) * v 25 + ((5 : ℤ) * v 26 + ((11 : ℤ) * v 27 + ((5 : ℤ) * v 28 + ((11 : ℤ) * v 29 + ((9 : ℤ) * v 30 + ((15 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma m9_m0_layer_0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 56))
    (_small : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([0,7,56,63] : List ℕ), v i = 1) :
    (-12 : ℤ) ≤ (-15 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (1 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-7 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-3 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-3 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (1 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-3 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (1 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (1 : ℤ) * v 29 + (1 : ℤ) * v 30 + (5 : ℤ) * v 31 + (-11 : ℤ) * v 32 + (-7 : ℤ) * v 33 + (-7 : ℤ) * v 34 + (-3 : ℤ) * v 35 + (-7 : ℤ) * v 36 + (-3 : ℤ) * v 37 + (-3 : ℤ) * v 38 + (1 : ℤ) * v 39 + (-7 : ℤ) * v 40 + (-3 : ℤ) * v 41 + (-3 : ℤ) * v 42 + (1 : ℤ) * v 43 + (-3 : ℤ) * v 44 + (1 : ℤ) * v 45 + (1 : ℤ) * v 46 + (5 : ℤ) * v 47 + (-7 : ℤ) * v 48 + (-3 : ℤ) * v 49 + (-3 : ℤ) * v 50 + (1 : ℤ) * v 51 + (-3 : ℤ) * v 52 + (1 : ℤ) * v 53 + (1 : ℤ) * v 54 + (5 : ℤ) * v 55 + (-3 : ℤ) * v 56 + (1 : ℤ) * v 57 + (1 : ℤ) * v 58 + (5 : ℤ) * v 59 + (1 : ℤ) * v 60 + (5 : ℤ) * v 61 + (5 : ℤ) * v 62 + (9 : ℤ) * v 63 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 63 ≤ -1 := neg_le_neg (_fixed 63 (by decide +kernel)).ge
  have hrow1 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow2 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow3 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow4 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow5 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow6 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow7 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow8 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow9 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow10 : v 11 ≤ 0 := (_small 11 (by decide +kernel)).le
  have hrow11 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow12 : v 13 ≤ 0 := (_small 13 (by decide +kernel)).le
  have hrow13 : v 14 ≤ 0 := (_small 14 (by decide +kernel)).le
  have hrow14 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow15 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow16 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow17 : v 19 ≤ 0 := (_small 19 (by decide +kernel)).le
  have hrow18 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow19 : v 21 ≤ 0 := (_small 21 (by decide +kernel)).le
  have hrow20 : v 22 ≤ 0 := (_small 22 (by decide +kernel)).le
  have hrow21 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow22 : v 25 ≤ 0 := (_small 25 (by decide +kernel)).le
  have hrow23 : v 26 ≤ 0 := (_small 26 (by decide +kernel)).le
  have hrow24 : v 28 ≤ 0 := (_small 28 (by decide +kernel)).le
  have hrow25 : v 32 ≤ 0 := (_small 32 (by decide +kernel)).le
  have hrow26 : v 33 ≤ 0 := (_small 33 (by decide +kernel)).le
  have hrow27 : v 34 ≤ 0 := (_small 34 (by decide +kernel)).le
  have hrow28 : v 35 ≤ 0 := (_small 35 (by decide +kernel)).le
  have hrow29 : v 36 ≤ 0 := (_small 36 (by decide +kernel)).le
  have hrow30 : v 37 ≤ 0 := (_small 37 (by decide +kernel)).le
  have hrow31 : v 38 ≤ 0 := (_small 38 (by decide +kernel)).le
  have hrow32 : v 40 ≤ 0 := (_small 40 (by decide +kernel)).le
  have hrow33 : v 41 ≤ 0 := (_small 41 (by decide +kernel)).le
  have hrow34 : v 42 ≤ 0 := (_small 42 (by decide +kernel)).le
  have hrow35 : v 44 ≤ 0 := (_small 44 (by decide +kernel)).le
  have hrow36 : v 48 ≤ 0 := (_small 48 (by decide +kernel)).le
  have hrow37 : v 49 ≤ 0 := (_small 49 (by decide +kernel)).le
  have hrow38 : v 50 ≤ 0 := (_small 50 (by decide +kernel)).le
  have hrow39 : v 52 ≤ 0 := (_small 52 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-15 : ℤ) * v 0 + (-11 : ℤ) * v 1 + (-11 : ℤ) * v 2 + (-7 : ℤ) * v 3 + (-11 : ℤ) * v 4 + (-7 : ℤ) * v 5 + (-7 : ℤ) * v 6 + (-3 : ℤ) * v 7 + (-11 : ℤ) * v 8 + (-7 : ℤ) * v 9 + (-7 : ℤ) * v 10 + (-3 : ℤ) * v 11 + (-7 : ℤ) * v 12 + (-3 : ℤ) * v 13 + (-3 : ℤ) * v 14 + (1 : ℤ) * v 15 + (-11 : ℤ) * v 16 + (-7 : ℤ) * v 17 + (-7 : ℤ) * v 18 + (-3 : ℤ) * v 19 + (-7 : ℤ) * v 20 + (-3 : ℤ) * v 21 + (-3 : ℤ) * v 22 + (1 : ℤ) * v 23 + (-7 : ℤ) * v 24 + (-3 : ℤ) * v 25 + (-3 : ℤ) * v 26 + (1 : ℤ) * v 27 + (-3 : ℤ) * v 28 + (1 : ℤ) * v 29 + (1 : ℤ) * v 30 + (5 : ℤ) * v 31 + (-11 : ℤ) * v 32 + (-7 : ℤ) * v 33 + (-7 : ℤ) * v 34 + (-3 : ℤ) * v 35 + (-7 : ℤ) * v 36 + (-3 : ℤ) * v 37 + (-3 : ℤ) * v 38 + (1 : ℤ) * v 39 + (-7 : ℤ) * v 40 + (-3 : ℤ) * v 41 + (-3 : ℤ) * v 42 + (1 : ℤ) * v 43 + (-3 : ℤ) * v 44 + (1 : ℤ) * v 45 + (1 : ℤ) * v 46 + (5 : ℤ) * v 47 + (-7 : ℤ) * v 48 + (-3 : ℤ) * v 49 + (-3 : ℤ) * v 50 + (1 : ℤ) * v 51 + (-3 : ℤ) * v 52 + (1 : ℤ) * v 53 + (1 : ℤ) * v 54 + (5 : ℤ) * v 55 + (-3 : ℤ) * v 56 + (1 : ℤ) * v 57 + (1 : ℤ) * v 58 + (5 : ℤ) * v 59 + (1 : ℤ) * v 60 + (5 : ℤ) * v 61 + (5 : ℤ) * v 62 + (9 : ℤ) * v 63 ≤ (-13 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 9 * hrow0 + 11 * hrow1 + 11 * hrow2 + 7 * hrow3 + 11 * hrow4 + 7 * hrow5 + 7 * hrow6 + 11 * hrow7 + 7 * hrow8 + 7 * hrow9 + 3 * hrow10 + 7 * hrow11 + 3 * hrow12 + 3 * hrow13 + 11 * hrow14 + 7 * hrow15 + 7 * hrow16 + 3 * hrow17 + 7 * hrow18 + 3 * hrow19 + 3 * hrow20 + 7 * hrow21 + 3 * hrow22 + 3 * hrow23 + 3 * hrow24 + 11 * hrow25 + 7 * hrow26 + 7 * hrow27 + 3 * hrow28 + 7 * hrow29 + 3 * hrow30 + 3 * hrow31 + 7 * hrow32 + 3 * hrow33 + 3 * hrow34 + 3 * hrow35 + 7 * hrow36 + 3 * hrow37 + 3 * hrow38 + 3 * hrow39 + (low 15) + (low 23) + (low 27) + (low 29) + (low 30) + 5 * (low 31) + (low 39) + (low 43) + (low 45) + (low 46) + 5 * (low 47) + (low 51) + (low 53) + (low 54) + 5 * (low 55) + (low 57) + (low 58) + 5 * (low 59) + (low 60) + 5 * (low 61) + 5 * (low 62) + 15 * (high 0) + 3 * (high 7) + 3 * (high 56)
  omega

private lemma m9_m0_layer_1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 56))
    (_small : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,36,40,48] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([63] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (7 : ℤ) * v 31 + (-9 : ℤ) * v 32 + (-5 : ℤ) * v 33 + (-5 : ℤ) * v 34 + (-1 : ℤ) * v 35 + (-5 : ℤ) * v 36 + (-1 : ℤ) * v 37 + (-1 : ℤ) * v 38 + (3 : ℤ) * v 39 + (-5 : ℤ) * v 40 + (-1 : ℤ) * v 41 + (-1 : ℤ) * v 42 + (3 : ℤ) * v 43 + (-1 : ℤ) * v 44 + (3 : ℤ) * v 45 + (3 : ℤ) * v 46 + (7 : ℤ) * v 47 + (-5 : ℤ) * v 48 + (-1 : ℤ) * v 49 + (-1 : ℤ) * v 50 + (3 : ℤ) * v 51 + (-1 : ℤ) * v 52 + (3 : ℤ) * v 53 + (3 : ℤ) * v 54 + (7 : ℤ) * v 55 + (-1 : ℤ) * v 56 + (3 : ℤ) * v 57 + (3 : ℤ) * v 58 + (7 : ℤ) * v 59 + (3 : ℤ) * v 60 + (7 : ℤ) * v 61 + (7 : ℤ) * v 62 + (11 : ℤ) * v 63 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 7 + v 25 - v 31 ≤ 1 := _join 7 25
  have hrow1 : v 21 + v 56 - v 61 ≤ 1 := _join 21 56
  have hrow2 : v 11 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 11)
  have hrow3 : v 13 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 13)
  have hrow4 : v 22 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 22)
  have hrow5 : v 28 - v 31 ≤ 0 := sub_nonpos.mpr (_gen0 28)
  have hrow6 : v 38 - v 39 ≤ 0 := sub_nonpos.mpr (_gen0 38)
  have hrow7 : v 50 - v 55 ≤ 0 := sub_nonpos.mpr (_gen0 50)
  have hrow8 : v 14 - v 62 ≤ 0 := sub_nonpos.mpr (_gen1 14)
  have hrow9 : v 19 - v 59 ≤ 0 := sub_nonpos.mpr (_gen1 19)
  have hrow10 : v 26 - v 58 ≤ 0 := sub_nonpos.mpr (_gen1 26)
  have hrow11 : v 35 - v 59 ≤ 0 := sub_nonpos.mpr (_gen1 35)
  have hrow12 : v 37 - v 61 ≤ 0 := sub_nonpos.mpr (_gen1 37)
  have hrow13 : v 41 - v 57 ≤ 0 := sub_nonpos.mpr (_gen1 41)
  have hrow14 : v 42 - v 58 ≤ 0 := sub_nonpos.mpr (_gen1 42)
  have hrow15 : v 44 - v 60 ≤ 0 := sub_nonpos.mpr (_gen1 44)
  have hrow16 : v 49 - v 57 ≤ 0 := sub_nonpos.mpr (_gen1 49)
  have hrow17 : v 52 - v 60 ≤ 0 := sub_nonpos.mpr (_gen1 52)
  have hrow18 : -v 63 ≤ -1 := neg_le_neg (_fixed 63 (by decide +kernel)).ge
  have hrow19 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow20 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow21 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow22 : v 3 ≤ 0 := (_small 3 (by decide +kernel)).le
  have hrow23 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow24 : v 5 ≤ 0 := (_small 5 (by decide +kernel)).le
  have hrow25 : v 6 ≤ 0 := (_small 6 (by decide +kernel)).le
  have hrow26 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow27 : v 9 ≤ 0 := (_small 9 (by decide +kernel)).le
  have hrow28 : v 10 ≤ 0 := (_small 10 (by decide +kernel)).le
  have hrow29 : v 12 ≤ 0 := (_small 12 (by decide +kernel)).le
  have hrow30 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow31 : v 17 ≤ 0 := (_small 17 (by decide +kernel)).le
  have hrow32 : v 18 ≤ 0 := (_small 18 (by decide +kernel)).le
  have hrow33 : v 20 ≤ 0 := (_small 20 (by decide +kernel)).le
  have hrow34 : v 24 ≤ 0 := (_small 24 (by decide +kernel)).le
  have hrow35 : v 32 ≤ 0 := (_small 32 (by decide +kernel)).le
  have hrow36 : v 33 ≤ 0 := (_small 33 (by decide +kernel)).le
  have hrow37 : v 34 ≤ 0 := (_small 34 (by decide +kernel)).le
  have hrow38 : v 36 ≤ 0 := (_small 36 (by decide +kernel)).le
  have hrow39 : v 40 ≤ 0 := (_small 40 (by decide +kernel)).le
  have hrow40 : v 48 ≤ 0 := (_small 48 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-13 : ℤ) * v 0 + (-9 : ℤ) * v 1 + (-9 : ℤ) * v 2 + (-5 : ℤ) * v 3 + (-9 : ℤ) * v 4 + (-5 : ℤ) * v 5 + (-5 : ℤ) * v 6 + (-1 : ℤ) * v 7 + (-9 : ℤ) * v 8 + (-5 : ℤ) * v 9 + (-5 : ℤ) * v 10 + (-1 : ℤ) * v 11 + (-5 : ℤ) * v 12 + (-1 : ℤ) * v 13 + (-1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-9 : ℤ) * v 16 + (-5 : ℤ) * v 17 + (-5 : ℤ) * v 18 + (-1 : ℤ) * v 19 + (-5 : ℤ) * v 20 + (-1 : ℤ) * v 21 + (-1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-5 : ℤ) * v 24 + (-1 : ℤ) * v 25 + (-1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (-1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (7 : ℤ) * v 31 + (-9 : ℤ) * v 32 + (-5 : ℤ) * v 33 + (-5 : ℤ) * v 34 + (-1 : ℤ) * v 35 + (-5 : ℤ) * v 36 + (-1 : ℤ) * v 37 + (-1 : ℤ) * v 38 + (3 : ℤ) * v 39 + (-5 : ℤ) * v 40 + (-1 : ℤ) * v 41 + (-1 : ℤ) * v 42 + (3 : ℤ) * v 43 + (-1 : ℤ) * v 44 + (3 : ℤ) * v 45 + (3 : ℤ) * v 46 + (7 : ℤ) * v 47 + (-5 : ℤ) * v 48 + (-1 : ℤ) * v 49 + (-1 : ℤ) * v 50 + (3 : ℤ) * v 51 + (-1 : ℤ) * v 52 + (3 : ℤ) * v 53 + (3 : ℤ) * v 54 + (7 : ℤ) * v 55 + (-1 : ℤ) * v 56 + (3 : ℤ) * v 57 + (3 : ℤ) * v 58 + (7 : ℤ) * v 59 + (3 : ℤ) * v 60 + (7 : ℤ) * v 61 + (7 : ℤ) * v 62 + (11 : ℤ) * v 63 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-10 : ℤ) := by
    linear_combination bad + hrow0 + hrow1 + hrow2 + hrow3 + hrow4 + hrow5 + hrow6 + hrow7 + hrow8 + hrow9 + hrow10 + hrow11 + hrow12 + hrow13 + hrow14 + hrow15 + hrow16 + hrow17 + 11 * hrow18 + 13 * hrow19 + 9 * hrow20 + 9 * hrow21 + 5 * hrow22 + 9 * hrow23 + 5 * hrow24 + 5 * hrow25 + 9 * hrow26 + 5 * hrow27 + 5 * hrow28 + 5 * hrow29 + 9 * hrow30 + 5 * hrow31 + 5 * hrow32 + 5 * hrow33 + 5 * hrow34 + 9 * hrow35 + 5 * hrow36 + 5 * hrow37 + 5 * hrow38 + 5 * hrow39 + 5 * hrow40 + (low 15) + 2 * (low 23) + 3 * (low 27) + 3 * (low 29) + 3 * (low 30) + 5 * (low 31) + 2 * (low 39) + 3 * (low 43) + 3 * (low 45) + 3 * (low 46) + 7 * (low 47) + 3 * (low 51) + 3 * (low 53) + 3 * (low 54) + 6 * (low 55) + (low 57) + (low 58) + 5 * (low 59) + (low 60) + 5 * (low 61) + 6 * (low 62)
  omega

private lemma m9_m0_layer_2 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 56))
    (_small : ∀ i ∈ ([0,1,2,4,8,16,32] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([63] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-11 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (9 : ℤ) * v 31 + (-7 : ℤ) * v 32 + (-3 : ℤ) * v 33 + (-3 : ℤ) * v 34 + (1 : ℤ) * v 35 + (-3 : ℤ) * v 36 + (1 : ℤ) * v 37 + (1 : ℤ) * v 38 + (5 : ℤ) * v 39 + (-3 : ℤ) * v 40 + (1 : ℤ) * v 41 + (1 : ℤ) * v 42 + (5 : ℤ) * v 43 + (1 : ℤ) * v 44 + (5 : ℤ) * v 45 + (5 : ℤ) * v 46 + (9 : ℤ) * v 47 + (-3 : ℤ) * v 48 + (1 : ℤ) * v 49 + (1 : ℤ) * v 50 + (5 : ℤ) * v 51 + (1 : ℤ) * v 52 + (5 : ℤ) * v 53 + (5 : ℤ) * v 54 + (9 : ℤ) * v 55 + (1 : ℤ) * v 56 + (5 : ℤ) * v 57 + (5 : ℤ) * v 58 + (9 : ℤ) * v 59 + (5 : ℤ) * v 60 + (9 : ℤ) * v 61 + (9 : ℤ) * v 62 + (13 : ℤ) * v 63 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 5 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 5)
  have hrow1 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 10)
  have hrow2 : v 12 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 12)
  have hrow3 : v 17 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 17)
  have hrow4 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 18)
  have hrow5 : v 24 - v 31 ≤ 0 := sub_nonpos.mpr (_gen0 24)
  have hrow6 : v 33 - v 39 ≤ 0 := sub_nonpos.mpr (_gen0 33)
  have hrow7 : v 36 - v 39 ≤ 0 := sub_nonpos.mpr (_gen0 36)
  have hrow8 : v 40 - v 47 ≤ 0 := sub_nonpos.mpr (_gen0 40)
  have hrow9 : v 48 - v 55 ≤ 0 := sub_nonpos.mpr (_gen0 48)
  have hrow10 : v 3 - v 59 ≤ 0 := sub_nonpos.mpr (_gen1 3)
  have hrow11 : v 5 - v 61 ≤ 0 := sub_nonpos.mpr (_gen1 5)
  have hrow12 : v 6 - v 62 ≤ 0 := sub_nonpos.mpr (_gen1 6)
  have hrow13 : v 9 - v 57 ≤ 0 := sub_nonpos.mpr (_gen1 9)
  have hrow14 : v 10 - v 58 ≤ 0 := sub_nonpos.mpr (_gen1 10)
  have hrow15 : v 17 - v 57 ≤ 0 := sub_nonpos.mpr (_gen1 17)
  have hrow16 : v 20 - v 60 ≤ 0 := sub_nonpos.mpr (_gen1 20)
  have hrow17 : v 34 - v 58 ≤ 0 := sub_nonpos.mpr (_gen1 34)
  have hrow18 : v 36 - v 60 ≤ 0 := sub_nonpos.mpr (_gen1 36)
  have hrow19 : v 48 - v 56 ≤ 0 := sub_nonpos.mpr (_gen1 48)
  have hrow20 : -v 63 ≤ -1 := neg_le_neg (_fixed 63 (by decide +kernel)).ge
  have hrow21 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow22 : v 1 ≤ 0 := (_small 1 (by decide +kernel)).le
  have hrow23 : v 2 ≤ 0 := (_small 2 (by decide +kernel)).le
  have hrow24 : v 4 ≤ 0 := (_small 4 (by decide +kernel)).le
  have hrow25 : v 8 ≤ 0 := (_small 8 (by decide +kernel)).le
  have hrow26 : v 16 ≤ 0 := (_small 16 (by decide +kernel)).le
  have hrow27 : v 32 ≤ 0 := (_small 32 (by decide +kernel)).le
  by_contra! hfail
  have bad : (-11 : ℤ) * v 0 + (-7 : ℤ) * v 1 + (-7 : ℤ) * v 2 + (-3 : ℤ) * v 3 + (-7 : ℤ) * v 4 + (-3 : ℤ) * v 5 + (-3 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-7 : ℤ) * v 8 + (-3 : ℤ) * v 9 + (-3 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-3 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (5 : ℤ) * v 15 + (-7 : ℤ) * v 16 + (-3 : ℤ) * v 17 + (-3 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-3 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (5 : ℤ) * v 23 + (-3 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (5 : ℤ) * v 27 + (1 : ℤ) * v 28 + (5 : ℤ) * v 29 + (5 : ℤ) * v 30 + (9 : ℤ) * v 31 + (-7 : ℤ) * v 32 + (-3 : ℤ) * v 33 + (-3 : ℤ) * v 34 + (1 : ℤ) * v 35 + (-3 : ℤ) * v 36 + (1 : ℤ) * v 37 + (1 : ℤ) * v 38 + (5 : ℤ) * v 39 + (-3 : ℤ) * v 40 + (1 : ℤ) * v 41 + (1 : ℤ) * v 42 + (5 : ℤ) * v 43 + (1 : ℤ) * v 44 + (5 : ℤ) * v 45 + (5 : ℤ) * v 46 + (9 : ℤ) * v 47 + (-3 : ℤ) * v 48 + (1 : ℤ) * v 49 + (1 : ℤ) * v 50 + (5 : ℤ) * v 51 + (1 : ℤ) * v 52 + (5 : ℤ) * v 53 + (5 : ℤ) * v 54 + (9 : ℤ) * v 55 + (1 : ℤ) * v 56 + (5 : ℤ) * v 57 + (5 : ℤ) * v 58 + (9 : ℤ) * v 59 + (5 : ℤ) * v 60 + (9 : ℤ) * v 61 + (9 : ℤ) * v 62 + (13 : ℤ) * v 63 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-14 : ℤ) := by
    linear_combination bad + hrow0 + 2 * hrow1 + 3 * hrow2 + hrow3 + 3 * hrow4 + 3 * hrow5 + 3 * hrow6 + 2 * hrow7 + 3 * hrow8 + 2 * hrow9 + 3 * hrow10 + 2 * hrow11 + 3 * hrow12 + 3 * hrow13 + hrow14 + 2 * hrow15 + 3 * hrow16 + 3 * hrow17 + hrow18 + hrow19 + 13 * hrow20 + 11 * hrow21 + 7 * hrow22 + 7 * hrow23 + 7 * hrow24 + 7 * hrow25 + 7 * hrow26 + 7 * hrow27 + (low 11) + (low 13) + (low 14) + (low 19) + (low 21) + (low 22) + (low 23) + (low 25) + (low 26) + 5 * (low 27) + (low 28) + 5 * (low 29) + 5 * (low 30) + 6 * (low 31) + (low 35) + (low 37) + (low 38) + (low 41) + (low 42) + 5 * (low 43) + (low 44) + 5 * (low 45) + 5 * (low 46) + 6 * (low 47) + (low 49) + (low 50) + 5 * (low 51) + (low 52) + 5 * (low 53) + 5 * (low 54) + 7 * (low 55) + (low 58) + 6 * (low 59) + (low 60) + 7 * (low 61) + 6 * (low 62)
  omega

private lemma m9_m0_layer_3 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_gen0 : ∀ i, v i ≤ v (i ||| 7))
    (_gen1 : ∀ i, v i ≤ v (i ||| 56))
    (_fixed : ∀ i ∈ ([63] : List ℕ), v i = 1) :
    (12 : ℤ) ≤ (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (3 : ℤ) * v 21 + (3 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (3 : ℤ) * v 25 + (3 : ℤ) * v 26 + (7 : ℤ) * v 27 + (3 : ℤ) * v 28 + (7 : ℤ) * v 29 + (7 : ℤ) * v 30 + (11 : ℤ) * v 31 + (-5 : ℤ) * v 32 + (-1 : ℤ) * v 33 + (-1 : ℤ) * v 34 + (3 : ℤ) * v 35 + (-1 : ℤ) * v 36 + (3 : ℤ) * v 37 + (3 : ℤ) * v 38 + (7 : ℤ) * v 39 + (-1 : ℤ) * v 40 + (3 : ℤ) * v 41 + (3 : ℤ) * v 42 + (7 : ℤ) * v 43 + (3 : ℤ) * v 44 + (7 : ℤ) * v 45 + (7 : ℤ) * v 46 + (11 : ℤ) * v 47 + (-1 : ℤ) * v 48 + (3 : ℤ) * v 49 + (3 : ℤ) * v 50 + (7 : ℤ) * v 51 + (3 : ℤ) * v 52 + (7 : ℤ) * v 53 + (7 : ℤ) * v 54 + (11 : ℤ) * v 55 + (3 : ℤ) * v 56 + (7 : ℤ) * v 57 + (7 : ℤ) * v 58 + (11 : ℤ) * v 59 + (7 : ℤ) * v 60 + (11 : ℤ) * v 61 + (11 : ℤ) * v 62 + (15 : ℤ) * v 63 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 7 + v 32 - v 39 ≤ 1 := _join 7 32
  have hrow1 : v 0 - v 7 ≤ 0 := sub_nonpos.mpr (_gen0 0)
  have hrow2 : v 8 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 8)
  have hrow3 : v 9 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 9)
  have hrow4 : v 10 - v 15 ≤ 0 := sub_nonpos.mpr (_gen0 10)
  have hrow5 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 16)
  have hrow6 : v 18 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 18)
  have hrow7 : v 20 - v 23 ≤ 0 := sub_nonpos.mpr (_gen0 20)
  have hrow8 : v 24 - v 31 ≤ 0 := sub_nonpos.mpr (_gen0 24)
  have hrow9 : v 32 - v 39 ≤ 0 := sub_nonpos.mpr (_gen0 32)
  have hrow10 : v 36 - v 39 ≤ 0 := sub_nonpos.mpr (_gen0 36)
  have hrow11 : v 40 - v 47 ≤ 0 := sub_nonpos.mpr (_gen0 40)
  have hrow12 : v 48 - v 55 ≤ 0 := sub_nonpos.mpr (_gen0 48)
  have hrow13 : v 0 - v 56 ≤ 0 := sub_nonpos.mpr (_gen1 0)
  have hrow14 : v 1 - v 57 ≤ 0 := sub_nonpos.mpr (_gen1 1)
  have hrow15 : v 2 - v 58 ≤ 0 := sub_nonpos.mpr (_gen1 2)
  have hrow16 : v 3 - v 59 ≤ 0 := sub_nonpos.mpr (_gen1 3)
  have hrow17 : v 4 - v 60 ≤ 0 := sub_nonpos.mpr (_gen1 4)
  have hrow18 : v 5 - v 61 ≤ 0 := sub_nonpos.mpr (_gen1 5)
  have hrow19 : v 6 - v 62 ≤ 0 := sub_nonpos.mpr (_gen1 6)
  have hrow20 : v 12 - v 60 ≤ 0 := sub_nonpos.mpr (_gen1 12)
  have hrow21 : v 17 - v 57 ≤ 0 := sub_nonpos.mpr (_gen1 17)
  have hrow22 : v 33 - v 57 ≤ 0 := sub_nonpos.mpr (_gen1 33)
  have hrow23 : v 34 - v 58 ≤ 0 := sub_nonpos.mpr (_gen1 34)
  have hrow24 : -v 63 ≤ -1 := neg_le_neg (_fixed 63 (by decide +kernel)).ge
  by_contra! hfail
  have bad : (-9 : ℤ) * v 0 + (-5 : ℤ) * v 1 + (-5 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-5 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (3 : ℤ) * v 7 + (-5 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (3 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (3 : ℤ) * v 13 + (3 : ℤ) * v 14 + (7 : ℤ) * v 15 + (-5 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (3 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (3 : ℤ) * v 21 + (3 : ℤ) * v 22 + (7 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (3 : ℤ) * v 25 + (3 : ℤ) * v 26 + (7 : ℤ) * v 27 + (3 : ℤ) * v 28 + (7 : ℤ) * v 29 + (7 : ℤ) * v 30 + (11 : ℤ) * v 31 + (-5 : ℤ) * v 32 + (-1 : ℤ) * v 33 + (-1 : ℤ) * v 34 + (3 : ℤ) * v 35 + (-1 : ℤ) * v 36 + (3 : ℤ) * v 37 + (3 : ℤ) * v 38 + (7 : ℤ) * v 39 + (-1 : ℤ) * v 40 + (3 : ℤ) * v 41 + (3 : ℤ) * v 42 + (7 : ℤ) * v 43 + (3 : ℤ) * v 44 + (7 : ℤ) * v 45 + (7 : ℤ) * v 46 + (11 : ℤ) * v 47 + (-1 : ℤ) * v 48 + (3 : ℤ) * v 49 + (3 : ℤ) * v 50 + (7 : ℤ) * v 51 + (3 : ℤ) * v 52 + (7 : ℤ) * v 53 + (7 : ℤ) * v 54 + (11 : ℤ) * v 55 + (3 : ℤ) * v 56 + (7 : ℤ) * v 57 + (7 : ℤ) * v 58 + (11 : ℤ) * v 59 + (7 : ℤ) * v 60 + (11 : ℤ) * v 61 + (11 : ℤ) * v 62 + (15 : ℤ) * v 63 ≤ (11 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 3 * hrow0 + 6 * hrow1 + 5 * hrow2 + hrow3 + hrow4 + 5 * hrow5 + hrow6 + hrow7 + hrow8 + 2 * hrow9 + hrow10 + hrow11 + hrow12 + 3 * hrow13 + 5 * hrow14 + 5 * hrow15 + hrow16 + 5 * hrow17 + hrow18 + hrow19 + hrow20 + hrow21 + hrow22 + hrow23 + 15 * hrow24 + 3 * (low 11) + 3 * (low 13) + 3 * (low 14) + 3 * (low 19) + 3 * (low 21) + 3 * (low 22) + 3 * (low 25) + 3 * (low 26) + 7 * (low 27) + 3 * (low 28) + 7 * (low 29) + 7 * (low 30) + 10 * (low 31) + 3 * (low 35) + 3 * (low 37) + 3 * (low 38) + (low 39) + 3 * (low 41) + 3 * (low 42) + 7 * (low 43) + 3 * (low 44) + 7 * (low 45) + 7 * (low 46) + 10 * (low 47) + 3 * (low 49) + 3 * (low 50) + 7 * (low 51) + 3 * (low 52) + 7 * (low 53) + 7 * (low 54) + 10 * (low 55) + (low 58) + 10 * (low 59) + (low 60) + 10 * (low 61) + 10 * (low 62)
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma fiber_m9_m0 (k : ℕ) (hk : k ≤ 3) (D : Finset (Finset (Fin 6)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D) (full : univ ∈ D) (zero : k = 0 → ∅ ∈ D)
    (minSize : ∀ U ∈ D, k + U.card = 0 ∨ 3 ≤ k + U.card)
    (fixS : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val)) ∈ D)
    (fixT : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (56 : ℕ).testBit a.val)) ∈ D)
    (noMeetS : ∀ U ∈ D, k + U.card = 3 →
      (U ∩ (univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val))).card ≠ 1 ∧
      (U ∩ (univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val))).card ≠ 2)
    (noMeetT : ∀ U ∈ D, k + U.card = 3 →
      (U ∩ (univ.filter (fun a : Fin 6 => (56 : ℕ).testBit a.val))).card ≠ 1 ∧
      (U ∩ (univ.filter (fun a : Fin 6 => (56 : ℕ).testBit a.val))).card ≠ 2) :
    (if k = 0 then -12 else if k = 3 then 12 else 0 : ℤ) ≤
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (k : ℤ) - 15) := by
  let d (i : ℕ) : Finset (Fin 6) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 6
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have fS := indicator_force D d du fixS
  have fT := indicator_force D d du fixT
  have stable : ∀ i, d i = univ ∨ (k = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 56)) → v i = 1 := by
    intro i h
    have hD : d i ∈ D := by
      rcases h with hi | ⟨hk0, hi | hi | hi⟩
      · exact hi ▸ full
      · exact hi ▸ zero hk0
      · rw [hi]; simpa using fixS ∅ (zero hk0)
      · rw [hi]; simpa using fixT ∅ (zero hk0)
    simp [v, hD]
  have exclude (i : ℕ)
      (bad : (0 < k + (d i).card ∧ k + (d i).card < 3) ∨
             (k + (d i).card = 3 ∧
               (((d i) ∩ d 7).card = 1 ∨ ((d i) ∩ d 7).card = 2 ∨
                ((d i) ∩ d 56).card = 1 ∨ ((d i) ∩ d 56).card = 2))) : v i = 0 := by
    have hn : d i ∉ D := by
      intro h
      rcases bad with hlt | ⟨h3, hS1 | hS2 | hT1 | hT2⟩
      · have := minSize _ h; omega
      · exact (noMeetS _ h h3).1 hS1
      · exact (noMeetS _ h h3).2 hS2
      · exact (noMeetT _ h h3).1 hT1
      · exact (noMeetT _ h h3).2 hT2
    simp [v, hn]
  have all : ((List.range 64).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 64).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  change _ ≤ ((List.range 64).map (fun i => (4 * ((d i).card : ℤ) + 2 * (k : ℤ) - 15) * v i)).sum
  interval_cases k
  · have hfx : ∀ i ∈ ([0,7,56,63] : List ℕ), d i = univ ∨ (0 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 56)) := by decide +kernel
    have hsm : ∀ i ∈ ([1,2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52] : List ℕ), (0 < 0 + (d i).card ∧ 0 + (d i).card < 3) ∨ (0 + (d i).card = 3 ∧ (((d i) ∩ d 7).card = 1 ∨ ((d i) ∩ d 7).card = 2 ∨ ((d i) ∩ d 56).card = 1 ∨ ((d i) ∩ d 56).card = 2)) := by decide +kernel
    have cert := m9_m0_layer_0 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (-12 : ℤ) ≤ ((-15 : ℤ) * v 0 + ((-11 : ℤ) * v 1 + ((-11 : ℤ) * v 2 + ((-7 : ℤ) * v 3 + ((-11 : ℤ) * v 4 + ((-7 : ℤ) * v 5 + ((-7 : ℤ) * v 6 + ((-3 : ℤ) * v 7 + ((-11 : ℤ) * v 8 + ((-7 : ℤ) * v 9 + ((-7 : ℤ) * v 10 + ((-3 : ℤ) * v 11 + ((-7 : ℤ) * v 12 + ((-3 : ℤ) * v 13 + ((-3 : ℤ) * v 14 + ((1 : ℤ) * v 15 + ((-11 : ℤ) * v 16 + ((-7 : ℤ) * v 17 + ((-7 : ℤ) * v 18 + ((-3 : ℤ) * v 19 + ((-7 : ℤ) * v 20 + ((-3 : ℤ) * v 21 + ((-3 : ℤ) * v 22 + ((1 : ℤ) * v 23 + ((-7 : ℤ) * v 24 + ((-3 : ℤ) * v 25 + ((-3 : ℤ) * v 26 + ((1 : ℤ) * v 27 + ((-3 : ℤ) * v 28 + ((1 : ℤ) * v 29 + ((1 : ℤ) * v 30 + ((5 : ℤ) * v 31 + ((-11 : ℤ) * v 32 + ((-7 : ℤ) * v 33 + ((-7 : ℤ) * v 34 + ((-3 : ℤ) * v 35 + ((-7 : ℤ) * v 36 + ((-3 : ℤ) * v 37 + ((-3 : ℤ) * v 38 + ((1 : ℤ) * v 39 + ((-7 : ℤ) * v 40 + ((-3 : ℤ) * v 41 + ((-3 : ℤ) * v 42 + ((1 : ℤ) * v 43 + ((-3 : ℤ) * v 44 + ((1 : ℤ) * v 45 + ((1 : ℤ) * v 46 + ((5 : ℤ) * v 47 + ((-7 : ℤ) * v 48 + ((-3 : ℤ) * v 49 + ((-3 : ℤ) * v 50 + ((1 : ℤ) * v 51 + ((-3 : ℤ) * v 52 + ((1 : ℤ) * v 53 + ((1 : ℤ) * v 54 + ((5 : ℤ) * v 55 + ((-3 : ℤ) * v 56 + ((1 : ℤ) * v 57 + ((1 : ℤ) * v 58 + ((5 : ℤ) * v 59 + ((1 : ℤ) * v 60 + ((5 : ℤ) * v 61 + ((5 : ℤ) * v 62 + ((9 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([63] : List ℕ), d i = univ ∨ (1 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 56)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,36,40,48] : List ℕ), (0 < 1 + (d i).card ∧ 1 + (d i).card < 3) ∨ (1 + (d i).card = 3 ∧ (((d i) ∩ d 7).card = 1 ∨ ((d i) ∩ d 7).card = 2 ∨ ((d i) ∩ d 56).card = 1 ∨ ((d i) ∩ d 56).card = 2)) := by decide +kernel
    have cert := m9_m0_layer_1 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-13 : ℤ) * v 0 + ((-9 : ℤ) * v 1 + ((-9 : ℤ) * v 2 + ((-5 : ℤ) * v 3 + ((-9 : ℤ) * v 4 + ((-5 : ℤ) * v 5 + ((-5 : ℤ) * v 6 + ((-1 : ℤ) * v 7 + ((-9 : ℤ) * v 8 + ((-5 : ℤ) * v 9 + ((-5 : ℤ) * v 10 + ((-1 : ℤ) * v 11 + ((-5 : ℤ) * v 12 + ((-1 : ℤ) * v 13 + ((-1 : ℤ) * v 14 + ((3 : ℤ) * v 15 + ((-9 : ℤ) * v 16 + ((-5 : ℤ) * v 17 + ((-5 : ℤ) * v 18 + ((-1 : ℤ) * v 19 + ((-5 : ℤ) * v 20 + ((-1 : ℤ) * v 21 + ((-1 : ℤ) * v 22 + ((3 : ℤ) * v 23 + ((-5 : ℤ) * v 24 + ((-1 : ℤ) * v 25 + ((-1 : ℤ) * v 26 + ((3 : ℤ) * v 27 + ((-1 : ℤ) * v 28 + ((3 : ℤ) * v 29 + ((3 : ℤ) * v 30 + ((7 : ℤ) * v 31 + ((-9 : ℤ) * v 32 + ((-5 : ℤ) * v 33 + ((-5 : ℤ) * v 34 + ((-1 : ℤ) * v 35 + ((-5 : ℤ) * v 36 + ((-1 : ℤ) * v 37 + ((-1 : ℤ) * v 38 + ((3 : ℤ) * v 39 + ((-5 : ℤ) * v 40 + ((-1 : ℤ) * v 41 + ((-1 : ℤ) * v 42 + ((3 : ℤ) * v 43 + ((-1 : ℤ) * v 44 + ((3 : ℤ) * v 45 + ((3 : ℤ) * v 46 + ((7 : ℤ) * v 47 + ((-5 : ℤ) * v 48 + ((-1 : ℤ) * v 49 + ((-1 : ℤ) * v 50 + ((3 : ℤ) * v 51 + ((-1 : ℤ) * v 52 + ((3 : ℤ) * v 53 + ((3 : ℤ) * v 54 + ((7 : ℤ) * v 55 + ((-1 : ℤ) * v 56 + ((3 : ℤ) * v 57 + ((3 : ℤ) * v 58 + ((7 : ℤ) * v 59 + ((3 : ℤ) * v 60 + ((7 : ℤ) * v 61 + ((7 : ℤ) * v 62 + ((11 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([63] : List ℕ), d i = univ ∨ (2 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 56)) := by decide +kernel
    have hsm : ∀ i ∈ ([0,1,2,4,8,16,32] : List ℕ), (0 < 2 + (d i).card ∧ 2 + (d i).card < 3) ∨ (2 + (d i).card = 3 ∧ (((d i) ∩ d 7).card = 1 ∨ ((d i) ∩ d 7).card = 2 ∨ ((d i) ∩ d 56).card = 1 ∨ ((d i) ∩ d 56).card = 2)) := by decide +kernel
    have cert := m9_m0_layer_2 v bit join fS fT (fun i hi => exclude i (hsm i hi)) (fun i hi => stable i (hfx i hi))
    change (0 : ℤ) ≤ ((-11 : ℤ) * v 0 + ((-7 : ℤ) * v 1 + ((-7 : ℤ) * v 2 + ((-3 : ℤ) * v 3 + ((-7 : ℤ) * v 4 + ((-3 : ℤ) * v 5 + ((-3 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-7 : ℤ) * v 8 + ((-3 : ℤ) * v 9 + ((-3 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-3 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((5 : ℤ) * v 15 + ((-7 : ℤ) * v 16 + ((-3 : ℤ) * v 17 + ((-3 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-3 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((5 : ℤ) * v 23 + ((-3 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((5 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((5 : ℤ) * v 29 + ((5 : ℤ) * v 30 + ((9 : ℤ) * v 31 + ((-7 : ℤ) * v 32 + ((-3 : ℤ) * v 33 + ((-3 : ℤ) * v 34 + ((1 : ℤ) * v 35 + ((-3 : ℤ) * v 36 + ((1 : ℤ) * v 37 + ((1 : ℤ) * v 38 + ((5 : ℤ) * v 39 + ((-3 : ℤ) * v 40 + ((1 : ℤ) * v 41 + ((1 : ℤ) * v 42 + ((5 : ℤ) * v 43 + ((1 : ℤ) * v 44 + ((5 : ℤ) * v 45 + ((5 : ℤ) * v 46 + ((9 : ℤ) * v 47 + ((-3 : ℤ) * v 48 + ((1 : ℤ) * v 49 + ((1 : ℤ) * v 50 + ((5 : ℤ) * v 51 + ((1 : ℤ) * v 52 + ((5 : ℤ) * v 53 + ((5 : ℤ) * v 54 + ((9 : ℤ) * v 55 + ((1 : ℤ) * v 56 + ((5 : ℤ) * v 57 + ((5 : ℤ) * v 58 + ((9 : ℤ) * v 59 + ((5 : ℤ) * v 60 + ((9 : ℤ) * v 61 + ((9 : ℤ) * v 62 + ((13 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    linarith only [cert]
  · have hfx : ∀ i ∈ ([63] : List ℕ), d i = univ ∨ (3 = 0 ∧ (d i = ∅ ∨ d i = d 7 ∨ d i = d 56)) := by decide +kernel
    have cert := m9_m0_layer_3 v bit join fS fT (fun i hi => stable i (hfx i hi))
    change (12 : ℤ) ≤ ((-9 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((7 : ℤ) * v 15 + ((-5 : ℤ) * v 16 + ((-1 : ℤ) * v 17 + ((-1 : ℤ) * v 18 + ((3 : ℤ) * v 19 + ((-1 : ℤ) * v 20 + ((3 : ℤ) * v 21 + ((3 : ℤ) * v 22 + ((7 : ℤ) * v 23 + ((-1 : ℤ) * v 24 + ((3 : ℤ) * v 25 + ((3 : ℤ) * v 26 + ((7 : ℤ) * v 27 + ((3 : ℤ) * v 28 + ((7 : ℤ) * v 29 + ((7 : ℤ) * v 30 + ((11 : ℤ) * v 31 + ((-5 : ℤ) * v 32 + ((-1 : ℤ) * v 33 + ((-1 : ℤ) * v 34 + ((3 : ℤ) * v 35 + ((-1 : ℤ) * v 36 + ((3 : ℤ) * v 37 + ((3 : ℤ) * v 38 + ((7 : ℤ) * v 39 + ((-1 : ℤ) * v 40 + ((3 : ℤ) * v 41 + ((3 : ℤ) * v 42 + ((7 : ℤ) * v 43 + ((3 : ℤ) * v 44 + ((7 : ℤ) * v 45 + ((7 : ℤ) * v 46 + ((11 : ℤ) * v 47 + ((-1 : ℤ) * v 48 + ((3 : ℤ) * v 49 + ((3 : ℤ) * v 50 + ((7 : ℤ) * v 51 + ((3 : ℤ) * v 52 + ((7 : ℤ) * v 53 + ((7 : ℤ) * v 54 + ((11 : ℤ) * v 55 + ((3 : ℤ) * v 56 + ((7 : ℤ) * v 57 + ((7 : ℤ) * v 58 + ((11 : ℤ) * v 59 + ((7 : ℤ) * v 60 + ((11 : ℤ) * v 61 + ((11 : ℤ) * v 62 + ((15 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    linarith only [cert]

private lemma weight_sum_const (X B : Finset (Fin 9)) (a d : ℕ) :
    (∑ i ∈ X, if i ∈ B then a else d) = a * (X ∩ B).card + d * (X \ B).card := by
  have yes : X.filter (· ∈ B) = X ∩ B := by ext; simp
  have no : X.filter (· ∉ B) = X \ B := by ext; simp
  rw [sum_ite, yes, no]
  simp [mul_comm]

private lemma weight_sum_two (X S T : Finset (Fin 9)) (a : ℕ) :
    (∑ i ∈ X, (1 + (if i ∈ S then a else 0) + (if i ∈ T then a else 0))) =
      X.card + a * (X ∩ S).card + a * (X ∩ T).card := by
  have hS : X.filter (· ∈ S) = X ∩ S := by ext; simp
  have hT : X.filter (· ∈ T) = X ∩ T := by ext; simp
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_ite,
    mul_zero, add_zero, hS, hT, mul_comm _ a]

private lemma pull_card {c : ℕ} (e : Fin c ↪ Fin 9) (_K : Finset (Fin 9))
    (_hK : Disjoint _K (univ.map e)) (Y : Finset (Fin 9)) (_hY : Y \ (univ.map e) = _K) :
    (univ.filter (fun j : Fin c => e j ∈ Y)).card = (Y ∩ univ.map e).card ∧
    (∀ H : Finset (Fin c),
      ((univ.filter (fun j : Fin c => e j ∈ Y)) ∩ H).card = (Y ∩ H.map e).card) := by
  constructor
  · have hmap : (univ.filter (fun j : Fin c => e j ∈ Y)).map e = Y ∩ univ.map e := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_inter]
      constructor
      · rintro ⟨j, hjY, rfl⟩; exact ⟨hjY, j, rfl⟩
      · rintro ⟨hxY, j, rfl⟩; exact ⟨j, hxY, rfl⟩
    rw [← hmap, card_map]
  · intro H
    have hmap : ((univ.filter (fun j : Fin c => e j ∈ Y)) ∩ H).map e = Y ∩ H.map e := by
      ext x
      simp only [mem_map, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, ⟨hjY, hjH⟩, rfl⟩; exact ⟨hjY, j, hjH, rfl⟩
      · rintro ⟨hxY, j, hjH, rfl⟩; exact ⟨j, ⟨hxY, hjH⟩, rfl⟩
    rw [← hmap, card_map]

private lemma case_four (F : Finset (Finset (Fin 9)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card) (S : Finset (Fin 9)) (hSF : S ∈ F) (hS4 : S.card = 4) :
    ∃ i : Fin 9, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨e, eqS⟩ := coordinates S hS4
  let B := (univ : Finset (Fin 4)).map e
  let w (i : Fin 9) : ℕ := if i ∈ B then 2 else 1
  have hw_sum (X : Finset (Fin 9)) : (∑ i ∈ X, w i) = 2 * (X ∩ B).card + 1 * (X \ B).card :=
    weight_sum_const X B 2 1
  have hBcard : B.card = 4 := by simp [B]
  have hUcard : (univ \ B).card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
  have hWtot : (∑ i : Fin 9, w i) = 13 := by
    have hu := hw_sum univ; simp only [univ_inter] at hu; rw [hu, hBcard, hUcard]
  apply witness F w (by rw [hWtot]; decide +kernel)
  rw [hWtot]
  suffices hnonneg : (0 : ℤ) ≤ ∑ X ∈ F, (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 13) by
    have hrewrite : ∀ X : Finset (Fin 9),
        (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 13) =
          2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - 13 := by
      intro X; rw [hw_sum X]; push_cast; ring
    simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
    have hcast : ((F.card : ℤ) * 13) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
    exact_mod_cast hcast
  have hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card := fun A hA hn => by have := hmin4 A hA hn; omega
  apply reassemble F B _ 10
  intro K hK
  have sub := mem_powerset.mp hK
  have dis : Disjoint K B := disjoint_left.mpr fun i hi hb => (mem_sdiff.mp (sub hi)).2 hb
  obtain ⟨uc, zero, top, _, fix, _, cardX, _, sums⟩ := slice_general F e K huc hempty huniv hmin3 sub
  let D := (univ : Finset (Finset (Fin 4))).filter fun U => K ∪ U.map e ∈ F
  have small4 (U : Finset (Fin 4)) (hUD : U ∈ D) : K.card + U.card = 0 ∨ 4 ≤ K.card + U.card := by
    have hmem : K ∪ U.map e ∈ F := (mem_filter.mp hUD).2
    by_cases hne : (K ∪ U.map e).Nonempty
    · exact Or.inr ((cardX U) ▸ hmin4 _ hmem hne)
    · have hz := not_nonempty_iff_eq_empty.mp hne
      exact Or.inl (by simpa [hz] using (cardX U).symm)
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 13)) =
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (K.card : ℤ) - 13) := by
    rw [← sums (fun U => 4 * (U.card : ℤ) + 2 * (K.card : ℤ) - 13)]
    apply sum_congr rfl
    intro Y hY
    have hyK := (mem_filter.mp hY).2
    rw [(pull_card e K dis Y hyK).1, hyK]
  rw [eq]
  by_cases hne : D.Nonempty
  · have htopD : univ ∈ D := nonempty_full D hne (fix univ (eqS ▸ hSF))
    have hk : K.card ≤ 5 := (card_le_card sub).trans_eq hUcard
    have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
    have hi : K = univ \ B ↔ K.card = 5 :=
      ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
    have res := fiber_m9_c4 K.card hk D uc htopD (fun h => zero (lo.mpr h)) small4
    have offset : (if K = univ \ B then (10 : ℤ) else 0) - (if K = ∅ then 10 else 0) =
        (if K.card = 0 then -10 else if K.card = 5 then 10 else 0) := by
      simp only [hi, lo]; split_ifs <;> omega
    rw [offset]; exact res
  · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, if_neg neU]; split_ifs <;> omega

private lemma case_unique_three (F : Finset (Finset (Fin 9)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (S : Finset (Fin 9)) (hSF : S ∈ F) (hS3 : S.card = 3)
    (honly : ∀ T ∈ F, T.card = 3 → T = S) :
    ∃ i : Fin 9, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨e, eqS⟩ := coordinates S hS3
  let B := (univ : Finset (Fin 3)).map e
  let w (i : Fin 9) : ℕ := if i ∈ B then 3 else 1
  have hw_sum (X : Finset (Fin 9)) : (∑ i ∈ X, w i) = 3 * (X ∩ B).card + 1 * (X \ B).card :=
    weight_sum_const X B 3 1
  have hBcard : B.card = 3 := by simp [B]
  have hUcard : (univ \ B).card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
  have hWtot : (∑ i : Fin 9, w i) = 15 := by
    have hu := hw_sum univ; simp only [univ_inter] at hu; rw [hu, hBcard, hUcard]
  apply witness F w (by rw [hWtot]; decide +kernel)
  rw [hWtot]
  suffices hnonneg : (0 : ℤ) ≤ ∑ X ∈ F, (6 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 15) by
    have hrewrite : ∀ X : Finset (Fin 9),
        (6 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 15) =
          2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - 15 := by
      intro X; rw [hw_sum X]; push_cast; ring
    simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
    have hcast : ((F.card : ℤ) * 15) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
    exact_mod_cast hcast
  apply reassemble F B _ 12
  intro K hK
  have sub := mem_powerset.mp hK
  have dis : Disjoint K B := disjoint_left.mpr fun i hi hb => (mem_sdiff.mp (sub hi)).2 hb
  obtain ⟨uc, zero, top, small, fix, _, cardX, ins, sums⟩ := slice_general F e K huc hempty huniv hmin3 sub
  let D := (univ : Finset (Finset (Fin 3))).filter fun U => K ∪ U.map e ∈ F
  have only3D (U : Finset (Fin 3)) (hUD : U ∈ D) (hc3 : K.card + U.card = 3) :
      K.card = 0 ∧ U = univ := by
    have hmem : K ∪ U.map e ∈ F := (mem_filter.mp hUD).2
    have heqS : K ∪ U.map e = B := (honly _ hmem ((cardX U).trans hc3)).trans eqS.symm
    have hUeq : U = univ := Finset.map_injective e <|
      (ins U).symm.trans (by change (K ∪ U.map e) ∩ B = B; rw [heqS, inter_self])
    have hk0 : K.card = 0 := by
      have hc : (K ∪ U.map e).card = K.card + U.card := cardX U
      rw [heqS, hBcard, hUeq, card_univ, Fintype.card_fin] at hc
      omega
    exact ⟨hk0, hUeq⟩
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      (6 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 15)) =
      ∑ U ∈ D, (6 * (U.card : ℤ) + 2 * (K.card : ℤ) - 15) := by
    rw [← sums (fun U => 6 * (U.card : ℤ) + 2 * (K.card : ℤ) - 15)]
    apply sum_congr rfl
    intro Y hY
    have hyK := (mem_filter.mp hY).2
    rw [(pull_card e K dis Y hyK).1, hyK]
  rw [eq]
  by_cases hne : D.Nonempty
  · have htopD : univ ∈ D := nonempty_full D hne (fix univ (eqS ▸ hSF))
    have hk : K.card ≤ 6 := (card_le_card sub).trans_eq hUcard
    have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
    have hi : K = univ \ B ↔ K.card = 6 :=
      ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
    have res := fiber_m9_u3 K.card hk D uc htopD (fun h => zero (lo.mpr h)) small only3D
    have offset : (if K = univ \ B then (12 : ℤ) else 0) - (if K = ∅ then 12 else 0) =
        (if K.card = 0 then -12 else if K.card = 6 then 12 else 0) := by
      simp only [hi, lo]; split_ifs <;> omega
    rw [offset]; exact res
  · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, if_neg neU]; split_ifs <;> omega

private lemma case_meet2 (F : Finset (Finset (Fin 9)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (S T : Finset (Fin 9)) (hSF : S ∈ F) (hTF : T ∈ F)
    (hS3 : S.card = 3) (hT3 : T.card = 3) (hST2 : (S ∩ T).card = 2) :
    ∃ i : Fin 9, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨e, eqB, eqS_raw, eqT_raw⟩ := two_three_coords S T hS3 hT3 hST2 (by decide +kernel)
  let S0 : Finset (Fin 4) := univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)
  let T0 : Finset (Fin 4) := univ.filter (fun a : Fin 4 => (11 : ℕ).testBit a.val)
  have hS0 : S0 = univ.filter (fun k : Fin 4 => k.val < 3) := by decide +kernel
  have hT0 : T0 = univ.filter (fun k : Fin 4 => k.val < 2 ∨ 3 ≤ k.val) := by decide +kernel
  have eqS : S0.map e = S := by rw [hS0]; exact eqS_raw
  have eqT : T0.map e = T := by rw [hT0]; exact eqT_raw
  let B := (univ : Finset (Fin 4)).map e
  let w (i : Fin 9) : ℕ := 1 + (if i ∈ S then 2 else 0) + (if i ∈ T then 2 else 0)
  have hw_sum (X : Finset (Fin 9)) : (∑ i ∈ X, w i) = X.card + 2 * (X ∩ S).card + 2 * (X ∩ T).card :=
    weight_sum_two X S T 2
  have hBcard : B.card = 4 := by simp [B]
  have hUcard : (univ \ B).card = 5 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
  have hWtot : (∑ i : Fin 9, w i) = 21 := by
    have hu := hw_sum univ
    simp only [univ_inter, card_univ, Fintype.card_fin, hS3, hT3] at hu
    omega
  apply witness F w (by rw [hWtot]; decide +kernel)
  rw [hWtot]
  suffices hnonneg : (0 : ℤ) ≤ ∑ X ∈ F,
      (2 * ((X.card : ℤ) + 2 * ((X ∩ S).card : ℤ) + 2 * ((X ∩ T).card : ℤ)) - 21) by
    have hrewrite : ∀ X : Finset (Fin 9),
        (2 * ((X.card : ℤ) + 2 * ((X ∩ S).card : ℤ) + 2 * ((X ∩ T).card : ℤ)) - 21) =
          2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - 21 := by
      intro X; rw [hw_sum X]; push_cast; ring
    simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
    have hcast : ((F.card : ℤ) * 21) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
    exact_mod_cast hcast
  apply reassemble F B _ 0
  intro K hK
  have sub := mem_powerset.mp hK
  have dis : Disjoint K B := disjoint_left.mpr fun i hi hb => (mem_sdiff.mp (sub hi)).2 hb
  obtain ⟨uc, zero, top, small, fix, _, _, _, sums⟩ := slice_general F e K huc hempty huniv hmin3 sub
  let D := (univ : Finset (Finset (Fin 4))).filter fun U => K ∪ U.map e ∈ F
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      (2 * ((X.card : ℤ) + 2 * ((X ∩ S).card : ℤ) + 2 * ((X ∩ T).card : ℤ)) - 21)) =
      ∑ U ∈ D, (2 * ((K.card : ℤ) + (U.card : ℤ) + 2 * ((U ∩ S0).card : ℤ) + 2 * ((U ∩ T0).card : ℤ)) - 21) := by
    rw [← sums (fun U => 2 * ((K.card : ℤ) + (U.card : ℤ) + 2 * ((U ∩ S0).card : ℤ) + 2 * ((U ∩ T0).card : ℤ)) - 21)]
    apply sum_congr rfl
    intro Y hY
    have hyK := (mem_filter.mp hY).2
    have hpc := pull_card e K dis Y hyK
    have hYcard : Y.card = (Y \ B).card + (Y ∩ B).card := by
      have h := card_inter_add_card_sdiff Y B; omega
    rw [hpc.1, hpc.2 S0, hpc.2 T0, eqS, eqT, hYcard, hyK]
    push_cast; ring
  rw [eq]
  by_cases hne : D.Nonempty
  · have htopD : univ ∈ D := nonempty_full D hne (fix univ (eqB ▸ huc S hSF T hTF))
    have hk : K.card ≤ 5 := (card_le_card sub).trans_eq hUcard
    have res := fiber_m9_m2 K.card hk D uc htopD (fun h => zero (card_eq_zero.mp h)) small
      (fix S0 (eqS ▸ hSF)) (fix T0 (eqT ▸ hTF))
    simpa only [ite_self, sub_zero] using res
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; simp

private lemma case_meet1 (F : Finset (Finset (Fin 9)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (S T : Finset (Fin 9)) (hSF : S ∈ F) (hTF : T ∈ F)
    (hS3 : S.card = 3) (hT3 : T.card = 3) (hST1 : (S ∩ T).card = 1)
    (hno2 : ∀ A ∈ F, ∀ C ∈ F, A.card = 3 → C.card = 3 → (A ∩ C).card ≠ 2) :
    ∃ i : Fin 9, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨e, eqB, eqS_raw, eqT_raw⟩ := two_three_coords S T hS3 hT3 hST1 (by decide +kernel)
  let S0 : Finset (Fin 5) := univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)
  let T0 : Finset (Fin 5) := univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val)
  have hS0 : S0 = univ.filter (fun k : Fin 5 => k.val < 3) := by decide +kernel
  have hT0 : T0 = univ.filter (fun k : Fin 5 => k.val < 1 ∨ 3 ≤ k.val) := by decide +kernel
  have eqS : S0.map e = S := by rw [hS0]; exact eqS_raw
  have eqT : T0.map e = T := by rw [hT0]; exact eqT_raw
  let B := (univ : Finset (Fin 5)).map e
  let w (i : Fin 9) : ℕ := 1 + (if i ∈ S then 1 else 0) + (if i ∈ T then 1 else 0)
  have hw_sum (X : Finset (Fin 9)) : (∑ i ∈ X, w i) = X.card + 1 * (X ∩ S).card + 1 * (X ∩ T).card :=
    weight_sum_two X S T 1
  have hBcard : B.card = 5 := by simp [B]
  have hUcard : (univ \ B).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
  have hWtot : (∑ i : Fin 9, w i) = 15 := by
    have hu := hw_sum univ
    simp only [univ_inter, card_univ, Fintype.card_fin, hS3, hT3] at hu
    omega
  apply witness F w (by rw [hWtot]; decide +kernel)
  rw [hWtot]
  suffices hnonneg : (0 : ℤ) ≤ ∑ X ∈ F,
      (2 * ((X.card : ℤ) + ((X ∩ S).card : ℤ) + ((X ∩ T).card : ℤ)) - 15) by
    have hrewrite : ∀ X : Finset (Fin 9),
        (2 * ((X.card : ℤ) + ((X ∩ S).card : ℤ) + ((X ∩ T).card : ℤ)) - 15) =
          2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - 15 := by
      intro X; rw [hw_sum X]; push_cast; ring
    simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
    have hcast : ((F.card : ℤ) * 15) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
    exact_mod_cast hcast
  apply reassemble F B _ 10
  intro K hK
  have sub := mem_powerset.mp hK
  have dis : Disjoint K B := disjoint_left.mpr fun i hi hb => (mem_sdiff.mp (sub hi)).2 hb
  obtain ⟨uc, zero, top, small, fix, interX, cardX, ins, sums⟩ := slice_general F e K huc hempty huniv hmin3 sub
  let D := (univ : Finset (Finset (Fin 5))).filter fun U => K ∪ U.map e ∈ F
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      (2 * ((X.card : ℤ) + ((X ∩ S).card : ℤ) + ((X ∩ T).card : ℤ)) - 15)) =
      ∑ U ∈ D, (2 * ((K.card : ℤ) + (U.card : ℤ) + ((U ∩ S0).card : ℤ) + ((U ∩ T0).card : ℤ)) - 15) := by
    rw [← sums (fun U => 2 * ((K.card : ℤ) + (U.card : ℤ) + ((U ∩ S0).card : ℤ) + ((U ∩ T0).card : ℤ)) - 15)]
    apply sum_congr rfl
    intro Y hY
    have hyK := (mem_filter.mp hY).2
    have hpc := pull_card e K dis Y hyK
    have hYcard : Y.card = (Y \ B).card + (Y ∩ B).card := by
      have h := card_inter_add_card_sdiff Y B; omega
    rw [hpc.1, hpc.2 S0, hpc.2 T0, eqS, eqT, hYcard, hyK]
    push_cast; ring
  rw [eq]
  by_cases hne : D.Nonempty
  · have htopD : univ ∈ D := nonempty_full D hne (fix univ (eqB ▸ huc S hSF T hTF))
    have hk : K.card ≤ 4 := (card_le_card sub).trans_eq hUcard
    have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
    have hi : K = univ \ B ↔ K.card = 4 :=
      ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
    have hnoS : ∀ U ∈ D, K.card + U.card = 3 → (U ∩ S0).card ≠ 2 := by
      intro U hUD hc3 hcap
      have hmem : K ∪ U.map e ∈ F := (mem_filter.mp hUD).2
      have hsubS : S ⊆ B := by change S ⊆ univ.map e; rw [eqB]; exact subset_union_left
      have hcapEq : ((K ∪ U.map e) ∩ S).card = (U ∩ S0).card := by
        have h1 : (K ∪ U.map e) ∩ S = ((K ∪ U.map e) ∩ B) ∩ S := by
          rw [inter_assoc, inter_eq_right.mpr hsubS]
        rw [h1, ins U, ← eqS, ← map_inter, card_map]
      exact hno2 _ hmem S hSF ((cardX U).trans hc3) hS3 (hcapEq.trans hcap)
    have hnoT : ∀ U ∈ D, K.card + U.card = 3 → (U ∩ T0).card ≠ 2 := by
      intro U hUD hc3 hcap
      have hmem : K ∪ U.map e ∈ F := (mem_filter.mp hUD).2
      have hsubT : T ⊆ B := by change T ⊆ univ.map e; rw [eqB]; exact subset_union_right
      have hcapEq : ((K ∪ U.map e) ∩ T).card = (U ∩ T0).card := by
        have h1 : (K ∪ U.map e) ∩ T = ((K ∪ U.map e) ∩ B) ∩ T := by
          rw [inter_assoc, inter_eq_right.mpr hsubT]
        rw [h1, ins U, ← eqT, ← map_inter, card_map]
      exact hno2 _ hmem T hTF ((cardX U).trans hc3) hT3 (hcapEq.trans hcap)
    have hnoPair : ∀ U ∈ D, ∀ V ∈ D, K.card + U.card = 3 → K.card + V.card = 3 →
        K.card + (U ∩ V).card ≠ 2 := by
      intro U hUD V hVD hu3 hv3 hcap
      exact hno2 _ (mem_filter.mp hUD).2 _ (mem_filter.mp hVD).2
        ((cardX U).trans hu3) ((cardX V).trans hv3) ((interX U V).trans hcap)
    have res := fiber_m9_m1 K.card hk D uc htopD (fun h => zero (lo.mpr h)) small
      (fix S0 (eqS ▸ hSF)) (fix T0 (eqT ▸ hTF)) hnoS hnoT hnoPair
    have offset : (if K = univ \ B then (10 : ℤ) else 0) - (if K = ∅ then 10 else 0) =
        (if K.card = 0 then -10 else if K.card = 4 then 10 else 0) := by
      simp only [hi, lo]; split_ifs <;> omega
    rw [offset]; exact res
  · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, if_neg neU]; split_ifs <;> omega

private lemma case_disjoint (F : Finset (Finset (Fin 9)))
    (hempty : ∅ ∈ F) (huniv : univ ∈ F) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (S T : Finset (Fin 9)) (hSF : S ∈ F) (hTF : T ∈ F)
    (hS3 : S.card = 3) (hT3 : T.card = 3) (hST0 : (S ∩ T).card = 0)
    (hno12 : ∀ A ∈ F, ∀ C ∈ F, A.card = 3 → C.card = 3 → (A ∩ C).card ≠ 1 ∧ (A ∩ C).card ≠ 2) :
    ∃ i : Fin 9, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  obtain ⟨e, eqB, eqS_raw, eqT_raw⟩ := two_three_coords S T hS3 hT3 hST0 (by decide +kernel)
  let S0 : Finset (Fin 6) := univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val)
  let T0 : Finset (Fin 6) := univ.filter (fun a : Fin 6 => (56 : ℕ).testBit a.val)
  have hS0 : S0 = univ.filter (fun k : Fin 6 => k.val < 3) := by decide +kernel
  have hT0 : T0 = univ.filter (fun k : Fin 6 => k.val < 0 ∨ 3 ≤ k.val) := by decide +kernel
  have eqS : S0.map e = S := by rw [hS0]; exact eqS_raw
  have eqT : T0.map e = T := by rw [hT0]; exact eqT_raw
  let B := (univ : Finset (Fin 6)).map e
  let w (i : Fin 9) : ℕ := if i ∈ B then 2 else 1
  have hw_sum (X : Finset (Fin 9)) : (∑ i ∈ X, w i) = 2 * (X ∩ B).card + 1 * (X \ B).card :=
    weight_sum_const X B 2 1
  have hBcard : B.card = 6 := by simp [B]
  have hUcard : (univ \ B).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hBcard]
  have hWtot : (∑ i : Fin 9, w i) = 15 := by
    have hu := hw_sum univ; simp only [univ_inter] at hu; rw [hu, hBcard, hUcard]
  apply witness F w (by rw [hWtot]; decide +kernel)
  rw [hWtot]
  suffices hnonneg : (0 : ℤ) ≤ ∑ X ∈ F, (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 15) by
    have hrewrite : ∀ X : Finset (Fin 9),
        (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 15) =
          2 * ((∑ i ∈ X, w i : ℕ) : ℤ) - 15 := by
      intro X; rw [hw_sum X]; push_cast; ring
    simp_rw [hrewrite, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hnonneg
    have hcast : ((F.card : ℤ) * 15) ≤ 2 * (∑ X ∈ F, ((∑ i ∈ X, w i : ℕ) : ℤ)) := by linarith
    exact_mod_cast hcast
  apply reassemble F B _ 12
  intro K hK
  have sub := mem_powerset.mp hK
  have dis : Disjoint K B := disjoint_left.mpr fun i hi hb => (mem_sdiff.mp (sub hi)).2 hb
  obtain ⟨uc, zero, top, small, fix, _, cardX, ins, sums⟩ := slice_general F e K huc hempty huniv hmin3 sub
  let D := (univ : Finset (Finset (Fin 6))).filter fun U => K ∪ U.map e ∈ F
  have eq : (∑ X ∈ F.filter (fun X => X \ B = K),
      (4 * ((X ∩ B).card : ℤ) + 2 * ((X \ B).card : ℤ) - 15)) =
      ∑ U ∈ D, (4 * (U.card : ℤ) + 2 * (K.card : ℤ) - 15) := by
    rw [← sums (fun U => 4 * (U.card : ℤ) + 2 * (K.card : ℤ) - 15)]
    apply sum_congr rfl
    intro Y hY
    have hyK := (mem_filter.mp hY).2
    rw [(pull_card e K dis Y hyK).1, hyK]
  rw [eq]
  by_cases hne : D.Nonempty
  · have htopD : univ ∈ D := nonempty_full D hne (fix univ (eqB ▸ huc S hSF T hTF))
    have hk : K.card ≤ 3 := (card_le_card sub).trans_eq hUcard
    have lo : K = ∅ ↔ K.card = 0 := card_eq_zero.symm
    have hi : K = univ \ B ↔ K.card = 3 :=
      ⟨fun h => h ▸ hUcard, fun h => eq_of_subset_of_card_le sub (by omega)⟩
    have hnoS : ∀ U ∈ D, K.card + U.card = 3 → (U ∩ S0).card ≠ 1 ∧ (U ∩ S0).card ≠ 2 := by
      intro U hUD hc3
      have hmem : K ∪ U.map e ∈ F := (mem_filter.mp hUD).2
      have hsubS : S ⊆ B := by change S ⊆ univ.map e; rw [eqB]; exact subset_union_left
      have hcapEq : ((K ∪ U.map e) ∩ S).card = (U ∩ S0).card := by
        have h1 : (K ∪ U.map e) ∩ S = ((K ∪ U.map e) ∩ B) ∩ S := by
          rw [inter_assoc, inter_eq_right.mpr hsubS]
        rw [h1, ins U, ← eqS, ← map_inter, card_map]
      rw [← hcapEq]
      exact hno12 _ hmem S hSF ((cardX U).trans hc3) hS3
    have hnoT : ∀ U ∈ D, K.card + U.card = 3 → (U ∩ T0).card ≠ 1 ∧ (U ∩ T0).card ≠ 2 := by
      intro U hUD hc3
      have hmem : K ∪ U.map e ∈ F := (mem_filter.mp hUD).2
      have hsubT : T ⊆ B := by change T ⊆ univ.map e; rw [eqB]; exact subset_union_right
      have hcapEq : ((K ∪ U.map e) ∩ T).card = (U ∩ T0).card := by
        have h1 : (K ∪ U.map e) ∩ T = ((K ∪ U.map e) ∩ B) ∩ T := by
          rw [inter_assoc, inter_eq_right.mpr hsubT]
        rw [h1, ins U, ← eqT, ← map_inter, card_map]
      rw [← hcapEq]
      exact hno12 _ hmem T hTF ((cardX U).trans hc3) hT3
    have res := fiber_m9_m0 K.card hk D uc htopD (fun h => zero (lo.mpr h)) small
      (fix S0 (eqS ▸ hSF)) (fix T0 (eqT ▸ hTF)) hnoS hnoT
    have offset : (if K = univ \ B then (12 : ℤ) else 0) - (if K = ∅ then 12 else 0) =
        (if K.card = 0 then -12 else if K.card = 3 then 12 else 0) := by
      simp only [hi, lo]; split_ifs <;> omega
    rw [offset]; exact res
  · have neU : K ≠ univ \ B := fun same => hne ⟨univ, top same⟩
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, if_neg neU]; split_ifs <;> omega

lemma prove_h1 : 
    ∀ (F : Finset (Finset (Fin 9))),
      ∅ ∈ F → Finset.univ ∈ F →
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
      ∃ k : Fin 9, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  intro F hempty huniv huc hmin3
  by_cases h3ex : ∃ S ∈ F, S.card = 3
  · by_cases hm2 : ∃ S ∈ F, ∃ T ∈ F, S.card = 3 ∧ T.card = 3 ∧ (S ∩ T).card = 2
    · obtain ⟨S, hSF, T, hTF, hS3, hT3, hST2⟩ := hm2
      exact case_meet2 F hempty huniv huc hmin3 S T hSF hTF hS3 hT3 hST2
    have hno2 : ∀ A ∈ F, ∀ C ∈ F, A.card = 3 → C.card = 3 → (A ∩ C).card ≠ 2 :=
      fun A hA C hC ha hc hcap => hm2 ⟨A, hA, C, hC, ha, hc, hcap⟩
    by_cases hm1 : ∃ S ∈ F, ∃ T ∈ F, S.card = 3 ∧ T.card = 3 ∧ (S ∩ T).card = 1
    · obtain ⟨S, hSF, T, hTF, hS3, hT3, hST1⟩ := hm1
      exact case_meet1 F hempty huniv huc hmin3 S T hSF hTF hS3 hT3 hST1 hno2
    have hno12 : ∀ A ∈ F, ∀ C ∈ F, A.card = 3 → C.card = 3 →
        (A ∩ C).card ≠ 1 ∧ (A ∩ C).card ≠ 2 :=
      fun A hA C hC ha hc => ⟨fun h1 => hm1 ⟨A, hA, C, hC, ha, hc, h1⟩, hno2 A hA C hC ha hc⟩
    by_cases hm0 : ∃ S ∈ F, ∃ T ∈ F, S.card = 3 ∧ T.card = 3 ∧ (S ∩ T).card = 0
    · obtain ⟨S, hSF, T, hTF, hS3, hT3, hST0⟩ := hm0
      exact case_disjoint F hempty huniv huc hmin3 S T hSF hTF hS3 hT3 hST0 hno12
    obtain ⟨S, hSF, hS3⟩ := h3ex
    refine case_unique_three F hempty huniv huc hmin3 S hSF hS3 ?_
    intro T hTF hT3
    have hle : (T ∩ S).card ≤ 3 := (card_le_card inter_subset_right).trans_eq hS3
    have hne0 : (T ∩ S).card ≠ 0 := fun h0 => hm0 ⟨T, hTF, S, hSF, hT3, hS3, h0⟩
    have ⟨hn1, hn2⟩ := hno12 T hTF S hSF hT3 hS3
    have heq3 : (T ∩ S).card = 3 := by omega
    have hsub : S ⊆ T := by
      have h1 : T ∩ S ⊆ S := inter_subset_right
      have heq : T ∩ S = S := eq_of_subset_of_card_le h1 (by rw [heq3, hS3])
      rw [← heq]
      exact inter_subset_left
    exact (eq_of_subset_of_card_le hsub (by rw [hS3, hT3])).symm
  · have hmin4 : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card := by
      intro A hAF hAne
      have h3 := hmin3 A hAF hAne
      have hne3 : A.card ≠ 3 := fun hc => h3ex ⟨A, hAF, hc⟩
      omega
    by_cases h4ex : ∃ S ∈ F, S.card = 4
    · obtain ⟨S, hSF, hS4⟩ := h4ex
      exact case_four F hempty huniv huc hmin4 S hSF hS4
    · refine min_five F hempty huniv ?_
      intro A hAF hAne
      have h4 := hmin4 A hAF hAne
      have hne4 : A.card ≠ 4 := fun hc => h4ex ⟨A, hAF, hc⟩
      omega

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H3.Nine

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1.H3 := by
  intro n F h7 h9 h0 hU huc hmin
  rcases Nat.lt_or_ge 8 n with h | h
  · obtain rfl : n = 9 := by omega
    exact OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H3.Nine.prove_h1 F h0 hU huc hmin
  · exact OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H3.Eight.prove_h1 n F (by omega) h h0 hU huc hmin
