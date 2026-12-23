import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Poonen eight-element theorem for normalized union-closed families whose nonempty members have
size at least three (mo-514705.R1.H2.R1.H1.R1.H1).

* For m <= 6 (and for m <= 8 when every nonempty member has size at least four), the empty set
  and full ground set balance or exceed the threshold under uniform unit weights.
* For m in {7, 8} when a three-element member S occurs, weighting coordinates in S by 3 and
  coordinates outside S by 1 decomposes over trace fibers on S: every interior fiber contributes
  nonnegatively, and the top fiber univ \ S compensates the empty-outside fiber.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H1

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

lemma prove_h1 : OMA.R_mo_514705_R1_H2_R1_H1_R1.H1 := by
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

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H1.prove_h1
