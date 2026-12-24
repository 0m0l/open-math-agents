import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Four distinct triples covering six points, any three of which already cover them, force an
abundant coordinate.

Double counting shows that every point lies in exactly two triples. Hence the triples form the Pasch
configuration or two linked pairs. In both cases the uniform weight on the six points works.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

open Finset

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

private def pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) : Finset (Fin c) :=
  univ.filter (fun i => e i ∈ X)

private lemma mem_pull {m c : ℕ} (e : Fin c ↪ Fin m) (X : Finset (Fin m)) (i : Fin c) :
    i ∈ pull e X ↔ e i ∈ X := by simp [pull]

private lemma score_sum {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) :
    ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) =
      ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  have h : ∀ X ∈ F, (if e i ∈ X then (1 : ℤ) else -1) =
      2 * (if e i ∈ X then (1 : ℤ) else 0) - 1 := by
    intro X _
    split_ifs <;> norm_num
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- Local weight criterion: a nonnegative weight on a finite window whose excess is nonnegative on
every union-closed trace that is stable under the members inside the window. -/
private lemma local_criterion {m c : ℕ} (F : Finset (Finset (Fin m))) (e : Fin c ↪ Fin m)
    (w : Fin c → ℤ) (hw0 : ∀ i, 0 ≤ w i) (hwp : 0 < ∑ i, w i)
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (loc : ∀ D : Finset (Finset (Fin c)), (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) →
      (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      0 ≤ ∑ U ∈ D, ∑ i, w i * (if i ∈ U then (1 : ℤ) else -1)) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin m), B = univ.map e := ⟨_, rfl⟩
  have pos : 0 ≤ ∑ X ∈ F, ∑ i, w i * (if e i ∈ X then (1 : ℤ) else -1) := by
    have maps : ∀ X ∈ F, X \ B ∈ F.image (· \ B) := fun X hX => mem_image_of_mem _ hX
    rw [← sum_fiberwise_of_maps_to maps]
    apply sum_nonneg
    intro K _
    have inj : ∀ X ∈ F.filter (fun X => X \ B = K), ∀ Y ∈ F.filter (fun X => X \ B = K),
        pull e X = pull e Y → X = Y := by
      intro X hX Y hY h
      have hx := (mem_filter.mp hX).2
      have hy := (mem_filter.mp hY).2
      ext a
      by_cases ha : a ∈ B
      · rw [hB] at ha
        obtain ⟨i, _, rfl⟩ := mem_map.mp ha
        rw [← mem_pull, ← mem_pull, h]
      · have h1 : a ∈ X \ B ↔ a ∈ Y \ B := by rw [hx, hy]
        simpa [ha] using h1
    have key := loc ((F.filter (fun X => X \ B = K)).image (pull e)) (by
      intro U hU V hV
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hV
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      obtain ⟨hYF, hYK⟩ := mem_filter.mp hY
      refine mem_image.mpr ⟨X ∪ Y, mem_filter.mpr ⟨huc X hXF Y hYF, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hYK, union_self]
      · ext i
        simp [mem_pull]) (by
      intro H hH U hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
      obtain ⟨hXF, hXK⟩ := mem_filter.mp hX
      have hz : H.map e \ B = ∅ := by
        rw [hB]
        exact sdiff_eq_empty_iff_subset.mpr (map_subset_map.mpr (subset_univ _))
      refine mem_image.mpr ⟨X ∪ H.map e, mem_filter.mpr ⟨huc X hXF _ hH, ?_⟩, ?_⟩
      · rw [union_sdiff_distrib, hXK, hz, union_empty]
      · ext i
        simp [mem_pull])
    rw [sum_image inj] at key
    simpa only [mem_pull] using key
  by_contra! h
  rw [score_sum] at pos
  have up : ∑ i, w i * (2 * ((F.filter (e i ∈ ·)).card : ℤ) - F.card) ≤ ∑ i, w i * (-1) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    have := h (e i)
    omega
  rw [← sum_mul] at up
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma cert_pasch (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force25 : ∀ i, v i ≤ v (i ||| 25))
    (force42 : ∀ i, v i ≤ v (i ||| 42))
    (force52 : ∀ i, v i ≤ v (i ||| 52)) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((2 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((2 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((2 : ℤ) * v 29 + ((2 : ℤ) * v 30 + ((4 : ℤ) * v 31 + ((-4 : ℤ) * v 32 + ((-2 : ℤ) * v 33 + ((-2 : ℤ) * v 34 + ((0 : ℤ) * v 35 + ((-2 : ℤ) * v 36 + ((0 : ℤ) * v 37 + ((0 : ℤ) * v 38 + ((2 : ℤ) * v 39 + ((-2 : ℤ) * v 40 + ((0 : ℤ) * v 41 + ((0 : ℤ) * v 42 + ((2 : ℤ) * v 43 + ((0 : ℤ) * v 44 + ((2 : ℤ) * v 45 + ((2 : ℤ) * v 46 + ((4 : ℤ) * v 47 + ((-2 : ℤ) * v 48 + ((0 : ℤ) * v 49 + ((0 : ℤ) * v 50 + ((2 : ℤ) * v 51 + ((0 : ℤ) * v 52 + ((2 : ℤ) * v 53 + ((2 : ℤ) * v 54 + ((4 : ℤ) * v 55 + ((0 : ℤ) * v 56 + ((2 : ℤ) * v 57 + ((2 : ℤ) * v 58 + ((4 : ℤ) * v 59 + ((2 : ℤ) * v 60 + ((4 : ℤ) * v 61 + ((4 : ℤ) * v 62 + ((6 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-6 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((2 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((2 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((2 : ℤ) * v 29 + ((2 : ℤ) * v 30 + ((4 : ℤ) * v 31 + ((-4 : ℤ) * v 32 + ((-2 : ℤ) * v 33 + ((-2 : ℤ) * v 34 + ((0 : ℤ) * v 35 + ((-2 : ℤ) * v 36 + ((0 : ℤ) * v 37 + ((0 : ℤ) * v 38 + ((2 : ℤ) * v 39 + ((-2 : ℤ) * v 40 + ((0 : ℤ) * v 41 + ((0 : ℤ) * v 42 + ((2 : ℤ) * v 43 + ((0 : ℤ) * v 44 + ((2 : ℤ) * v 45 + ((2 : ℤ) * v 46 + ((4 : ℤ) * v 47 + ((-2 : ℤ) * v 48 + ((0 : ℤ) * v 49 + ((0 : ℤ) * v 50 + ((2 : ℤ) * v 51 + ((0 : ℤ) * v 52 + ((2 : ℤ) * v 53 + ((2 : ℤ) * v 54 + ((4 : ℤ) * v 55 + ((0 : ℤ) * v 56 + ((2 : ℤ) * v 57 + ((2 : ℤ) * v 58 + ((4 : ℤ) * v 59 + ((2 : ℤ) * v 60 + ((4 : ℤ) * v 61 + ((4 : ℤ) * v 62 + ((6 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ≤ (-2 : ℤ) := by omega
  rcases bit 0 with hs | hs
  · have r0 : v 12 ≤ v 15 := force7 12
    have r1 : v 16 ≤ v 23 := force7 16
    have r2 : v 32 ≤ v 39 := force7 32
    have r3 : v 40 ≤ v 47 := force7 40
    have r4 : v 54 ≤ v 55 := force7 54
    have r5 : v 60 ≤ v 63 := force7 60
    have r6 : v 2 ≤ v 27 := force25 2
    have r7 : v 4 ≤ v 29 := force25 4
    have r8 : v 6 ≤ v 31 := force25 6
    have r9 : v 23 ≤ v 31 := force25 23
    have r10 : v 32 ≤ v 57 := force25 32
    have r11 : v 34 ≤ v 59 := force25 34
    have r12 : v 1 ≤ v 43 := force42 1
    have r13 : v 5 ≤ v 47 := force42 5
    have r14 : v 17 ≤ v 59 := force42 17
    have r15 : v 20 ≤ v 62 := force42 20
    have r16 : v 36 ≤ v 46 := force42 36
    have r17 : v 48 ≤ v 58 := force42 48
    have r18 : v 53 ≤ v 63 := force42 53
    have r19 : v 1 ≤ v 53 := force52 1
    have r20 : v 2 ≤ v 54 := force52 2
    have r21 : v 3 ≤ v 55 := force52 3
    have r22 : v 8 ≤ v 60 := force52 8
    have r23 : v 9 ≤ v 61 := force52 9
    have r24 : v 10 ≤ v 62 := force52 10
    have r25 : v 18 ≤ v 54 := force52 18
    have r26 : v 24 ≤ v 60 := force52 24
    have r27 : v 29 ≤ v 61 := force52 29
    have r28 : v 33 ≤ v 53 := force52 33
    have r29 : -v 30 ≤ 0 := low 30
    have r30 : -v 45 ≤ 0 := low 45
    have r31 : -v 51 ≤ 0 := low 51
    have r32 : v 0 ≤ 0 := hs.le
    have hf : (0 : ℤ) ≤ (-2 : ℤ) := by
      linear_combination 1 * bad + 2 * r0 + 4 * r1 + 2 * r2 + 2 * r3 + 2 * r4 + 4 * r5 + 2 * r6 + 4 * r7 + 2 * r8 + 2 * r9 + 2 * r10 + 2 * r11 + 2 * r12 + 2 * r13 + 2 * r14 + 2 * r15 + 2 * r16 + 2 * r17 + 2 * r18 + 2 * r19 + 2 * r20 + 2 * r21 + 4 * r22 + 2 * r23 + 2 * r24 + 2 * r25 + 2 * r26 + 2 * r27 + 2 * r28 + 2 * r29 + 2 * r30 + 2 * r31 + 6 * r32
    omega
  · have r0 : v 8 ≤ v 15 := force7 8
    have r1 : v 16 ≤ v 23 := force7 16
    have r2 : v 25 ≤ v 31 := force7 25
    have r3 : v 32 ≤ v 39 := force7 32
    have r4 : v 42 ≤ v 47 := force7 42
    have r5 : v 52 ≤ v 55 := force7 52
    have r6 : v 0 ≤ v 25 := force25 0
    have r7 : v 2 ≤ v 27 := force25 2
    have r8 : v 4 ≤ v 29 := force25 4
    have r9 : v 32 ≤ v 57 := force25 32
    have r10 : v 42 ≤ v 59 := force25 42
    have r11 : v 52 ≤ v 61 := force25 52
    have r12 : v 0 ≤ v 42 := force42 0
    have r13 : v 1 ≤ v 43 := force42 1
    have r14 : v 12 ≤ v 46 := force42 12
    have r15 : v 16 ≤ v 58 := force42 16
    have r16 : v 48 ≤ v 58 := force42 48
    have r17 : v 52 ≤ v 62 := force42 52
    have r18 : v 0 ≤ v 52 := force52 0
    have r19 : v 1 ≤ v 53 := force52 1
    have r20 : v 2 ≤ v 54 := force52 2
    have r21 : v 8 ≤ v 60 := force52 8
    have r22 : v 18 ≤ v 54 := force52 18
    have r23 : v 33 ≤ v 53 := force52 33
    have r24 : v 10 + v 20 - v 30 ≤ 1 := join 10 20
    have r25 : v 2 + v 24 - v 26 ≤ 1 := join 2 24
    have r26 : v 17 + v 32 - v 49 ≤ 1 := join 17 32
    have r27 : v 18 + v 33 - v 51 ≤ 1 := join 18 33
    have r28 : v 12 + v 34 - v 46 ≤ 1 := join 12 34
    have r29 : v 9 + v 36 - v 45 ≤ 1 := join 9 36
    have r30 : v 24 + v 36 - v 60 ≤ 1 := join 24 36
    have r31 : v 3 + v 40 - v 43 ≤ 1 := join 3 40
    have r32 : v 5 + v 40 - v 45 ≤ 1 := join 5 40
    have r33 : v 9 + v 40 - v 41 ≤ 1 := join 9 40
    have r34 : v 24 + v 41 - v 57 ≤ 1 := join 24 41
    have r35 : v 3 + v 48 - v 51 ≤ 1 := join 3 48
    have r36 : v 34 + v 49 - v 51 ≤ 1 := join 34 49
    have r37 : v 25 + v 62 - v 63 ≤ 1 := join 25 62
    have r38 : v 1 ≤ 1 := high 1
    have r39 : v 4 ≤ 1 := high 4
    have r40 : v 5 ≤ 1 := high 5
    have r41 : v 6 ≤ 1 := high 6
    have r42 : v 8 ≤ 1 := high 8
    have r43 : v 16 ≤ 1 := high 16
    have r44 : v 17 ≤ 1 := high 17
    have r45 : v 26 ≤ 1 := high 26
    have r46 : -v 0 ≤ -1 := by omega
    have hf : (0 : ℤ) ≤ (-10 : ℤ) := by
      linear_combination 5 * bad + 10 * r0 + 10 * r1 + 20 * r2 + 10 * r3 + 20 * r4 + 20 * r5 + 50 * r6 + 10 * r7 + 10 * r8 + 8 * r9 + 20 * r10 + 20 * r11 + 40 * r12 + 4 * r13 + 2 * r14 + 4 * r15 + 6 * r16 + 50 * r17 + 90 * r18 + 4 * r19 + 4 * r20 + 8 * r21 + 6 * r22 + 6 * r23 + 10 * r24 + 6 * r25 + 2 * r26 + 4 * r27 + 8 * r28 + 8 * r29 + 2 * r30 + 6 * r31 + 2 * r32 + 2 * r33 + 2 * r34 + 4 * r35 + 2 * r36 + 30 * r37 + 12 * r38 + 10 * r39 + 8 * r40 + 10 * r41 + 2 * r42 + 6 * r43 + 8 * r44 + 6 * r45 + 150 * r46
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma local_pasch (D : Finset (Finset (Fin 6)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen25 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (25 : ℕ).testBit a.val)) ∈ D)
    (gen42 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (42 : ℕ).testBit a.val)) ∈ D)
    (gen52 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (52 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 6) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 6
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force25 : ∀ i, v i ≤ v (i ||| 25) := indicator_force D d du gen25
  have force42 : ∀ i, v i ≤ v (i ||| 42) := indicator_force D d du gen42
  have force52 : ∀ i, v i ≤ v (i ||| 52) := indicator_force D d du gen52
  have all : ((List.range 64).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 64).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 64,
      (∑ j, (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-6, -4, -4, -2, -4, -2, -2, 0, -4, -2, -2, 0, -2, 0, 0, 2, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -2, 0, 0, 2, 0, 2, 2, 4, 0, 2, 2, 4, 2, 4, 4, 6] : List ℤ).getD i 0 := by decide +kernel
  have hm : (List.range 64).map (fun i =>
      (∑ j, (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 64).map (fun i =>
        ([-6, -4, -4, -2, -4, -2, -2, 0, -4, -2, -2, 0, -2, 0, 0, 2, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -2, 0, 0, 2, 0, 2, 2, 4, 0, 2, 2, 4, 2, 4, 4, 6] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_pasch v bit join force7 force25 force42 force52

private lemma type_pasch {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (a b c d x y : Fin m) (hn : [a, b, c, d, x, y].Nodup)
    (h7 : ({a, b, c} : Finset (Fin m)) ∈ F)
    (h25 : ({a, d, x} : Finset (Fin m)) ∈ F)
    (h42 : ({b, d, y} : Finset (Fin m)) ∈ F)
    (h52 : ({c, x, y} : Finset (Fin m)) ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  let e : Fin 6 ↪ Fin m := ⟨[a, b, c, d, x, y].get, List.nodup_iff_injective_get.mp hn⟩
  apply local_criterion F e (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) (by decide +kernel) (by decide +kernel) huc
  intro D closed gens
  apply local_pasch D closed
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h7
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (25 : ℕ).testBit a.val)) = {0, 3, 4} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h25
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (42 : ℕ).testBit a.val)) = {1, 3, 5} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h42
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (52 : ℕ).testBit a.val)) = {2, 4, 5} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h52

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma cert_ladder (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force11 : ∀ i, v i ≤ v (i ||| 11))
    (force52 : ∀ i, v i ≤ v (i ||| 52))
    (force56 : ∀ i, v i ≤ v (i ||| 56)) :
    (0 : ℤ) ≤ (-6 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((2 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((2 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((2 : ℤ) * v 29 + ((2 : ℤ) * v 30 + ((4 : ℤ) * v 31 + ((-4 : ℤ) * v 32 + ((-2 : ℤ) * v 33 + ((-2 : ℤ) * v 34 + ((0 : ℤ) * v 35 + ((-2 : ℤ) * v 36 + ((0 : ℤ) * v 37 + ((0 : ℤ) * v 38 + ((2 : ℤ) * v 39 + ((-2 : ℤ) * v 40 + ((0 : ℤ) * v 41 + ((0 : ℤ) * v 42 + ((2 : ℤ) * v 43 + ((0 : ℤ) * v 44 + ((2 : ℤ) * v 45 + ((2 : ℤ) * v 46 + ((4 : ℤ) * v 47 + ((-2 : ℤ) * v 48 + ((0 : ℤ) * v 49 + ((0 : ℤ) * v 50 + ((2 : ℤ) * v 51 + ((0 : ℤ) * v 52 + ((2 : ℤ) * v 53 + ((2 : ℤ) * v 54 + ((4 : ℤ) * v 55 + ((0 : ℤ) * v 56 + ((2 : ℤ) * v 57 + ((2 : ℤ) * v 58 + ((4 : ℤ) * v 59 + ((2 : ℤ) * v 60 + ((4 : ℤ) * v 61 + ((4 : ℤ) * v 62 + ((6 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-6 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((0 : ℤ) * v 7 + ((-4 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((0 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((0 : ℤ) * v 13 + ((0 : ℤ) * v 14 + ((2 : ℤ) * v 15 + ((-4 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((0 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((0 : ℤ) * v 21 + ((0 : ℤ) * v 22 + ((2 : ℤ) * v 23 + ((-2 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((2 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((2 : ℤ) * v 29 + ((2 : ℤ) * v 30 + ((4 : ℤ) * v 31 + ((-4 : ℤ) * v 32 + ((-2 : ℤ) * v 33 + ((-2 : ℤ) * v 34 + ((0 : ℤ) * v 35 + ((-2 : ℤ) * v 36 + ((0 : ℤ) * v 37 + ((0 : ℤ) * v 38 + ((2 : ℤ) * v 39 + ((-2 : ℤ) * v 40 + ((0 : ℤ) * v 41 + ((0 : ℤ) * v 42 + ((2 : ℤ) * v 43 + ((0 : ℤ) * v 44 + ((2 : ℤ) * v 45 + ((2 : ℤ) * v 46 + ((4 : ℤ) * v 47 + ((-2 : ℤ) * v 48 + ((0 : ℤ) * v 49 + ((0 : ℤ) * v 50 + ((2 : ℤ) * v 51 + ((0 : ℤ) * v 52 + ((2 : ℤ) * v 53 + ((2 : ℤ) * v 54 + ((4 : ℤ) * v 55 + ((0 : ℤ) * v 56 + ((2 : ℤ) * v 57 + ((2 : ℤ) * v 58 + ((4 : ℤ) * v 59 + ((2 : ℤ) * v 60 + ((4 : ℤ) * v 61 + ((4 : ℤ) * v 62 + ((6 : ℤ) * v 63 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ≤ (-2 : ℤ) := by omega
  rcases bit 7 with hs | hs
  · have r0 : v 0 ≤ v 7 := force7 0
    have r1 : v 1 ≤ v 7 := force7 1
    have r2 : v 2 ≤ v 7 := force7 2
    have r3 : v 3 ≤ v 7 := force7 3
    have r4 : v 4 ≤ v 7 := force7 4
    have r5 : v 5 ≤ v 7 := force7 5
    have r6 : v 6 ≤ v 7 := force7 6
    have r7 : v 8 ≤ v 15 := force7 8
    have r8 : v 16 ≤ v 23 := force7 16
    have r9 : v 24 ≤ v 31 := force7 24
    have r10 : v 32 ≤ v 39 := force7 32
    have r11 : v 40 ≤ v 47 := force7 40
    have r12 : v 48 ≤ v 55 := force7 48
    have r13 : v 60 ≤ v 63 := force7 60
    have r14 : v 16 ≤ v 27 := force11 16
    have r15 : v 20 ≤ v 31 := force11 20
    have r16 : v 32 ≤ v 43 := force11 32
    have r17 : v 36 ≤ v 47 := force11 36
    have r18 : v 8 ≤ v 60 := force52 8
    have r19 : v 10 ≤ v 62 := force52 10
    have r20 : v 12 ≤ v 60 := force52 12
    have r21 : v 18 ≤ v 54 := force52 18
    have r22 : v 33 ≤ v 53 := force52 33
    have r23 : v 57 ≤ v 61 := force52 57
    have r24 : v 9 ≤ v 57 := force56 9
    have r25 : v 17 ≤ v 57 := force56 17
    have r26 : v 34 ≤ v 58 := force56 34
    have r27 : -v 29 ≤ 0 := low 29
    have r28 : -v 30 ≤ 0 := low 30
    have r29 : -v 45 ≤ 0 := low 45
    have r30 : -v 46 ≤ 0 := low 46
    have r31 : -v 51 ≤ 0 := low 51
    have r32 : -v 55 ≤ 0 := low 55
    have r33 : -v 59 ≤ 0 := low 59
    have r34 : -v 61 ≤ 0 := low 61
    have r35 : -v 62 ≤ 0 := low 62
    have r36 : -v 63 ≤ 0 := low 63
    have r37 : v 7 ≤ 0 := hs.le
    have hf : (0 : ℤ) ≤ (-2 : ℤ) := by
      linear_combination 1 * bad + 6 * r0 + 4 * r1 + 4 * r2 + 2 * r3 + 4 * r4 + 2 * r5 + 2 * r6 + 2 * r7 + 2 * r8 + 2 * r9 + 2 * r10 + 2 * r11 + 2 * r12 + 2 * r13 + 2 * r14 + 2 * r15 + 2 * r16 + 2 * r17 + 2 * r18 + 2 * r19 + 2 * r20 + 2 * r21 + 2 * r22 + 2 * r23 + 2 * r24 + 2 * r25 + 2 * r26 + 2 * r27 + 2 * r28 + 2 * r29 + 2 * r30 + 2 * r31 + 2 * r32 + 4 * r33 + 2 * r34 + 2 * r35 + 4 * r36 + 24 * r37
    omega
  · have r0 : v 16 ≤ v 23 := force7 16
    have r1 : v 24 ≤ v 31 := force7 24
    have r2 : v 32 ≤ v 39 := force7 32
    have r3 : v 40 ≤ v 47 := force7 40
    have r4 : v 7 ≤ v 15 := force11 7
    have r5 : v 16 ≤ v 27 := force11 16
    have r6 : v 20 ≤ v 31 := force11 20
    have r7 : v 32 ≤ v 43 := force11 32
    have r8 : v 34 ≤ v 43 := force11 34
    have r9 : v 36 ≤ v 47 := force11 36
    have r10 : v 56 ≤ v 59 := force11 56
    have r11 : v 1 ≤ v 53 := force52 1
    have r12 : v 2 ≤ v 54 := force52 2
    have r13 : v 7 ≤ v 55 := force52 7
    have r14 : v 9 ≤ v 61 := force52 9
    have r15 : v 10 ≤ v 62 := force52 10
    have r16 : v 56 ≤ v 60 := force52 56
    have r17 : v 57 ≤ v 61 := force52 57
    have r18 : v 0 ≤ v 56 := force56 0
    have r19 : v 1 ≤ v 57 := force56 1
    have r20 : v 2 ≤ v 58 := force56 2
    have r21 : v 5 ≤ v 61 := force56 5
    have r22 : v 6 ≤ v 62 := force56 6
    have r23 : v 7 ≤ v 63 := force56 7
    have r24 : v 33 ≤ v 57 := force56 33
    have r25 : v 4 + v 17 - v 21 ≤ 1 := join 4 17
    have r26 : v 4 + v 18 - v 22 ≤ 1 := join 4 18
    have r27 : v 8 + v 21 - v 29 ≤ 1 := join 8 21
    have r28 : v 8 + v 22 - v 30 ≤ 1 := join 8 22
    have r29 : v 15 + v 32 - v 47 ≤ 1 := join 15 32
    have r30 : v 12 + v 33 - v 45 ≤ 1 := join 12 33
    have r31 : v 12 + v 34 - v 46 ≤ 1 := join 12 34
    have r32 : v 9 + v 36 - v 45 ≤ 1 := join 9 36
    have r33 : v 3 + v 48 - v 51 ≤ 1 := join 3 48
    have r34 : -v 46 ≤ 0 := low 46
    have r35 : -v 7 ≤ -1 := by omega
    have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination 1 * bad + 2 * r0 + 2 * r1 + 2 * r2 + 2 * r3 + 3 * r4 + 2 * r5 + 2 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 4 * r10 + 2 * r11 + 2 * r12 + 4 * r13 + 1 * r14 + 2 * r15 + 2 * r16 + 1 * r17 + 6 * r18 + 2 * r19 + 2 * r20 + 2 * r21 + 2 * r22 + 6 * r23 + 1 * r24 + 2 * r25 + 2 * r26 + 2 * r27 + 2 * r28 + 1 * r29 + 1 * r30 + 1 * r31 + 1 * r32 + 2 * r33 + 1 * r34 + 13 * r35
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma local_ladder (D : Finset (Finset (Fin 6)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen11 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (11 : ℕ).testBit a.val)) ∈ D)
    (gen52 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (52 : ℕ).testBit a.val)) ∈ D)
    (gen56 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 6 => (56 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 6) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 6
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force11 : ∀ i, v i ≤ v (i ||| 11) := indicator_force D d du gen11
  have force52 : ∀ i, v i ≤ v (i ||| 52) := indicator_force D d du gen52
  have force56 : ∀ i, v i ≤ v (i ||| 56) := indicator_force D d du gen56
  have all : ((List.range 64).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 64).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 64,
      (∑ j, (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-6, -4, -4, -2, -4, -2, -2, 0, -4, -2, -2, 0, -2, 0, 0, 2, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -2, 0, 0, 2, 0, 2, 2, 4, 0, 2, 2, 4, 2, 4, 4, 6] : List ℤ).getD i 0 := by decide +kernel
  have hm : (List.range 64).map (fun i =>
      (∑ j, (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 64).map (fun i =>
        ([-6, -4, -4, -2, -4, -2, -2, 0, -4, -2, -2, 0, -2, 0, 0, 2, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4, -2, 0, 0, 2, 0, 2, 2, 4, 0, 2, 2, 4, 2, 4, 4, 6] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_ladder v bit join force7 force11 force52 force56

private lemma type_ladder {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (a b c d x y : Fin m) (hn : [a, b, c, d, x, y].Nodup)
    (h7 : ({a, b, c} : Finset (Fin m)) ∈ F)
    (h11 : ({a, b, d} : Finset (Fin m)) ∈ F)
    (h52 : ({c, x, y} : Finset (Fin m)) ∈ F)
    (h56 : ({d, x, y} : Finset (Fin m)) ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  let e : Fin 6 ↪ Fin m := ⟨[a, b, c, d, x, y].get, List.nodup_iff_injective_get.mp hn⟩
  apply local_criterion F e (![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) (by decide +kernel) (by decide +kernel) huc
  intro D closed gens
  apply local_ladder D closed
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h7
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (11 : ℕ).testBit a.val)) = {0, 1, 3} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h11
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (52 : ℕ).testBit a.val)) = {2, 4, 5} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h52
  · apply gens
    have hd : (univ.filter (fun a : Fin 6 => (56 : ℕ).testBit a.val)) = {3, 4, 5} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h56

private lemma triple_eq {m : ℕ} {A : Finset (Fin m)} (cA : A.card = 3) {p q r : Fin m}
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    A = {p, q, r} := by
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · intro t
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    exacts [hp, hq, hr]
  · rw [cA, card_eq_three.mpr ⟨p, q, r, h1, h2, h3, rfl⟩]

private def Deg {m : ℕ} (A B C D : Finset (Fin m)) : Prop :=
  ∀ x, x ∈ A ∪ B ∪ C ∪ D →
    (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) + (if x ∈ C then 1 else 0) +
      (if x ∈ D then 1 else 0) = 2

private lemma deg_of_cover {m : ℕ} (A B C D : Finset (Fin m))
    (cA : A.card = 3) (cB : B.card = 3) (cC : C.card = 3) (cD : D.card = 3)
    (h1 : 6 ≤ (A ∪ B ∪ C).card) (h2 : 6 ≤ (A ∪ B ∪ D).card)
    (h3 : 6 ≤ (A ∪ C ∪ D).card) (h4 : 6 ≤ (B ∪ C ∪ D).card)
    (hu : (A ∪ B ∪ C ∪ D).card ≤ 6) : Deg A B C D ∧ (A ∪ B ∪ C ∪ D).card = 6 := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin m), U = A ∪ B ∪ C ∪ D := ⟨_, rfl⟩
  unfold Deg
  rw [← hU] at hu ⊢
  have mU (x : Fin m) : x ∈ U ↔ (((x ∈ A ∨ x ∈ B) ∨ x ∈ C) ∨ x ∈ D) := by
    rw [hU]
    simp only [mem_union]
  have s1 : A ∪ B ∪ C = U := eq_of_subset_of_card_le (by intro x; rw [mU]; simp only [mem_union]; tauto) (by omega)
  have s2 : A ∪ B ∪ D = U := eq_of_subset_of_card_le (by intro x; rw [mU]; simp only [mem_union]; tauto) (by omega)
  have s3 : A ∪ C ∪ D = U := eq_of_subset_of_card_le (by intro x; rw [mU]; simp only [mem_union]; tauto) (by omega)
  have s4 : B ∪ C ∪ D = U := eq_of_subset_of_card_le (by intro x; rw [mU]; simp only [mem_union]; tauto) (by omega)
  have cU : U.card = 6 := by rw [s1] at h1; omega
  have tot (S : Finset (Fin m)) (hS : S ⊆ U) : ∑ x ∈ U, (if x ∈ S then 1 else 0) = S.card := by
    rw [sum_ite_mem, inter_eq_right.mpr hS]
    simp
  have two : ∀ x ∈ U, 2 ≤ (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) +
      (if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0) := by
    intro x hx
    have t1 := s1 ▸ hx
    have t2 := s2 ▸ hx
    have t3 := s3 ▸ hx
    have t4 := s4 ▸ hx
    simp only [mem_union] at t1 t2 t3 t4
    split_ifs <;> first | omega | (exfalso; tauto)
  have total : ∑ x ∈ U, 2 = ∑ x ∈ U, ((if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) +
      (if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0)) := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      tot A (by intro x; rw [mU]; tauto), tot B (by intro x; rw [mU]; tauto),
      tot C (by intro x; rw [mU]; tauto), tot D (by intro x; rw [mU]; tauto),
      sum_const, cU, cA, cB, cC, cD]
    rfl
  exact ⟨fun x hx => ((sum_eq_sum_iff_of_le two).mp total x hx).symm, cU⟩

private lemma Deg.swap23 {m : ℕ} {A B C D : Finset (Fin m)} (h : Deg A B C D) : Deg A C B D := by
  intro x hx
  have := h x (by simp only [mem_union] at hx ⊢; tauto)
  omega

private lemma Deg.swap12 {m : ℕ} {A B C D : Finset (Fin m)} (h : Deg A B C D) : Deg B A C D := by
  intro x hx
  have := h x (by simp only [mem_union] at hx ⊢; tauto)
  omega

private lemma Deg.swap34 {m : ℕ} {A B C D : Finset (Fin m)} (h : Deg A B C D) : Deg A B D C := by
  intro x hx
  have := h x (by simp only [mem_union] at hx ⊢; tauto)
  omega

private lemma Deg.out {m : ℕ} {A B C D : Finset (Fin m)} (h : Deg A B C D) {x : Fin m}
    (ha : x ∈ A) (hb : x ∈ B) : x ∉ C ∧ x ∉ D := by
  have := h x (by simp [ha])
  by_cases c : x ∈ C <;> by_cases d : x ∈ D <;> simp [ha, hb, c, d] at this ⊢

private lemma Deg.other {m : ℕ} {A B C D : Finset (Fin m)} (h : Deg A B C D) {x : Fin m}
    (ha : x ∈ A) (hb : x ∉ B) (hc : x ∉ C) : x ∈ D := by
  have := h x (by simp [ha])
  by_contra d
  simp [ha, hb, hc, d] at this

/-- Two of the triples share two points. -/
private lemma linked {m : ℕ} (F : Finset (Finset (Fin m))) (A B C D : Finset (Fin m))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (hD : D ∈ F)
    (cA : A.card = 3) (cB : B.card = 3) (cC : C.card = 3) (cD : D.card = 3)
    (hdeg : Deg A B C D) (hi : (A ∩ B).card = 2) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  have e1 := card_sdiff_add_card_inter A B
  have e2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at e2
  obtain ⟨a, b, hab, hI⟩ := card_eq_two.mp hi
  obtain ⟨c, hc⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
  obtain ⟨d, hd⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  have ma : a ∈ A ∩ B := by rw [hI]; simp
  have mb : b ∈ A ∩ B := by rw [hI]; simp
  have mc : c ∈ A \ B := by rw [hc]; simp
  have md : d ∈ B \ A := by rw [hd]; simp
  have onlyA (t : Fin m) (h : t ∈ A) (h' : t ∉ B) : t = c := by
    have : t ∈ A \ B := mem_sdiff.mpr ⟨h, h'⟩
    rw [hc] at this
    exact mem_singleton.mp this
  have onlyB (t : Fin m) (h : t ∈ B) (h' : t ∉ A) : t = d := by
    have : t ∈ B \ A := mem_sdiff.mpr ⟨h, h'⟩
    rw [hd] at this
    exact mem_singleton.mp this
  rw [mem_inter] at ma mb
  rw [mem_sdiff] at mc md
  have hac : a ≠ c := fun h => mc.2 (h ▸ ma.2)
  have hbc : b ≠ c := fun h => mc.2 (h ▸ mb.2)
  have had : a ≠ d := fun h => md.2 (h ▸ ma.1)
  have hbd : b ≠ d := fun h => md.2 (h ▸ mb.1)
  have hcd : c ≠ d := fun h => md.2 (h ▸ mc.1)
  have eA := triple_eq cA ma.1 mb.1 mc.1 hab hac hbc
  have eB := triple_eq cB ma.2 mb.2 md.1 hab had hbd
  have oa := hdeg.out ma.1 ma.2
  have ob := hdeg.out mb.1 mb.2
  -- A point of `C` outside `D` is `c` or `d`, and conversely.
  have CD (t : Fin m) (h : t ∈ C) (h' : t ∉ D) : t = c ∨ t = d := by
    have := hdeg t (by simp [h])
    by_cases x : t ∈ A <;> by_cases y : t ∈ B <;> simp [h, h', x, y] at this
    · exact Or.inl (onlyA t x y)
    · exact Or.inr (onlyB t y x)
  have DC (t : Fin m) (h : t ∈ D) (h' : t ∉ C) : t = c ∨ t = d := by
    have := hdeg t (by simp [h])
    by_cases x : t ∈ A <;> by_cases y : t ∈ B <;> simp [h, h', x, y] at this
    · exact Or.inl (onlyA t x y)
    · exact Or.inr (onlyB t y x)
  have both (t : Fin m) (h : t ∈ C) (h' : t ∈ D) : t ∉ A ∧ t ∉ B := by
    have := hdeg t (by simp [h])
    by_cases x : t ∈ A <;> by_cases y : t ∈ B <;> simp [h, h', x, y] at this ⊢
  have xc : (c ∈ C ∧ c ∉ D) ∨ (c ∈ D ∧ c ∉ C) := by
    have := hdeg c (by simp [mc.1])
    by_cases x : c ∈ C <;> by_cases y : c ∈ D <;> simp [mc.1, mc.2, x, y] at this ⊢
  have xd : (d ∈ C ∧ d ∉ D) ∨ (d ∈ D ∧ d ∉ C) := by
    have := hdeg d (by simp [md.1])
    by_cases x : d ∈ C <;> by_cases y : d ∈ D <;> simp [md.1, md.2, x, y] at this ⊢
  have f1 := card_sdiff_add_card_inter C D
  have f2 := card_sdiff_add_card_inter D C
  rw [inter_comm D C] at f2
  have finish : ∀ P ∈ F, ∀ Q ∈ F, P.card = 3 → Q.card = 3 → c ∈ P → c ∉ Q → d ∈ Q → d ∉ P →
      (∀ t ∈ P, t ∉ Q → t = c ∨ t = d) → (∀ t, t ∈ P → t ∈ Q → t ∉ A ∧ t ∉ B) →
      ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
    intro P hP Q hQ cP cQ cinP cQ' dQ dP hPQ hb
    have s : P \ Q = {c} := by
      ext t
      simp only [mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨h, h'⟩
        rcases hPQ t h h' with rfl | rfl
        · rfl
        · exact absurd h dP
      · rintro rfl
        exact ⟨cinP, cQ'⟩
    have f := card_sdiff_add_card_inter P Q
    rw [s, card_singleton, cP] at f
    obtain ⟨x, y, hxy, hE⟩ := card_eq_two.mp (show (P ∩ Q).card = 2 by omega)
    have mx := mem_inter.mp (show x ∈ P ∩ Q by rw [hE]; simp)
    have my := mem_inter.mp (show y ∈ P ∩ Q by rw [hE]; simp)
    have nx := hb x mx.1 mx.2
    have ny := hb y my.1 my.2
    have hcx : c ≠ x := fun h => cQ' (h ▸ mx.2)
    have hcy : c ≠ y := fun h => cQ' (h ▸ my.2)
    have hdx : d ≠ x := fun h => dP (h ▸ mx.1)
    have hdy : d ≠ y := fun h => dP (h ▸ my.1)
    have hax : a ≠ x := fun h => nx.1 (h ▸ ma.1)
    have hay : a ≠ y := fun h => ny.1 (h ▸ ma.1)
    have hbx : b ≠ x := fun h => nx.1 (h ▸ mb.1)
    have hby : b ≠ y := fun h => ny.1 (h ▸ mb.1)
    refine type_ladder F huc a b c d x y ?_ (eA ▸ hA) (eB ▸ hB)
      (triple_eq cP cinP mx.1 my.1 hcx hcy hxy ▸ hP) (triple_eq cQ dQ mx.2 my.2 hdx hdy hxy ▸ hQ)
    simp [hab, hac, had, hax, hay, hbc, hbd, hbx, hby, hcd, hcx, hcy, hdx, hdy, hxy]
  -- `c` and `d` cannot lie in the same one of `C`, `D`, by cardinality.
  rcases xc with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases xd with ⟨d1, d2⟩ | ⟨d1, d2⟩
  · exfalso
    have z : D \ C = ∅ := by
      ext t
      simp only [mem_sdiff, notMem_empty, iff_false, not_and, not_not]
      intro h
      by_contra h'
      rcases DC t h h' with rfl | rfl
      · exact c2 h
      · exact d2 h
    have z' : (C \ D).card ≠ 0 := card_ne_zero_of_mem (mem_sdiff.mpr ⟨c1, c2⟩)
    rw [z, card_empty] at f2
    omega
  · exact finish C hC D hD cC cD c1 c2 d1 d2 CD both
  · exact finish D hD C hC cD cC c1 c2 d1 d2 DC (fun t h h' => both t h' h)
  · exfalso
    have z : C \ D = ∅ := by
      ext t
      simp only [mem_sdiff, notMem_empty, iff_false, not_and, not_not]
      intro h
      by_contra h'
      rcases CD t h h' with rfl | rfl
      · exact c2 h
      · exact d2 h
    have z' : (D \ C).card ≠ 0 := card_ne_zero_of_mem (mem_sdiff.mpr ⟨c1, c2⟩)
    rw [z, card_empty] at f1
    omega

private lemma meets {m : ℕ} {A B C D : Finset (Fin m)} (cA : A.card = 3) (hdeg : Deg A B C D)
    (h1 : (A ∩ B).card ≤ 1) (h2 : (A ∩ C).card ≤ 1) (h3 : (A ∩ D).card ≤ 1) :
    (A ∩ B).Nonempty ∧ (A ∩ C).Nonempty ∧ (A ∩ D).Nonempty := by
  classical
  have cov : A ⊆ A ∩ B ∪ A ∩ C ∪ A ∩ D := by
    intro x hx
    simp only [mem_union, mem_inter, hx, true_and]
    by_cases b : x ∈ B
    · exact Or.inl (Or.inl b)
    by_cases c : x ∈ C
    · exact Or.inl (Or.inr c)
    exact Or.inr (hdeg.other hx b c)
  have q := card_le_card cov
  have q1 := card_union_le (A ∩ B ∪ A ∩ C) (A ∩ D)
  have q2 := card_union_le (A ∩ B) (A ∩ C)
  refine ⟨card_pos.mp ?_, card_pos.mp ?_, card_pos.mp ?_⟩ <;> omega

private lemma inter_le_two {m : ℕ} {A B : Finset (Fin m)} (cA : A.card = 3) (cB : B.card = 3)
    (h : A ≠ B) : (A ∩ B).card ≤ 2 := by
  by_contra! hlt
  have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h (h1.symm.trans h2)

lemma prove : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  classical
  intro m F A B C D huc hA hB hC hD cA cB cC cD nAB nAC nAD nBC nBD nCD h1 h2 h3 h4 hu
  have g : Deg A B C D := (deg_of_cover A B C D cA cB cC cD h1 h2 h3 h4 hu).1
  have gAC : Deg A C B D := g.swap23
  have gAD : Deg A D B C := g.swap34.swap23
  have gBC : Deg B C A D := g.swap12.swap23
  have gBD : Deg B D A C := g.swap12.swap34.swap23
  have gCD : Deg C D A B := gAC.swap12.swap34.swap23
  have iAB := inter_le_two cA cB nAB
  have iAC := inter_le_two cA cC nAC
  have iAD := inter_le_two cA cD nAD
  have iBC := inter_le_two cB cC nBC
  have iBD := inter_le_two cB cD nBD
  have iCD := inter_le_two cC cD nCD
  by_cases k1 : (A ∩ B).card = 2
  · exact linked F A B C D huc hA hB hC hD cA cB cC cD g k1
  by_cases k2 : (A ∩ C).card = 2
  · exact linked F A C B D huc hA hC hB hD cA cC cB cD gAC k2
  by_cases k3 : (A ∩ D).card = 2
  · exact linked F A D B C huc hA hD hB hC cA cD cB cC gAD k3
  by_cases k4 : (B ∩ C).card = 2
  · exact linked F B C A D huc hB hC hA hD cB cC cA cD gBC k4
  by_cases k5 : (B ∩ D).card = 2
  · exact linked F B D A C huc hB hD hA hC cB cD cA cC gBD k5
  by_cases k6 : (C ∩ D).card = 2
  · exact linked F C D A B huc hC hD hA hB cC cD cA cB gCD k6
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩⟩ := meets cA g (by omega) (by omega) (by omega)
  obtain ⟨⟨s, hs⟩, _, ⟨t, ht⟩⟩ := meets cB gBC (by omega) (by rw [inter_comm]; omega) (by omega)
  obtain ⟨⟨u, hu'⟩, _, _⟩ := meets cC gCD (by omega) (by rw [inter_comm]; omega)
    (by rw [inter_comm]; omega)
  rw [mem_inter] at hp hq hr hs ht hu'
  have op := g.out hp.1 hp.2
  have oq := gAC.out hq.1 hq.2
  have or' := gAD.out hr.1 hr.2
  have os := gBC.out hs.1 hs.2
  have ot := gBD.out ht.1 ht.2
  have ou := gCD.out hu'.1 hu'.2
  have pq : p ≠ q := fun h => oq.1 (h ▸ hp.2)
  have pr : p ≠ r := fun h => or'.1 (h ▸ hp.2)
  have ps : p ≠ s := fun h => os.1 (h ▸ hp.1)
  have pt : p ≠ t := fun h => ot.1 (h ▸ hp.1)
  have pu : p ≠ u := fun h => ou.1 (h ▸ hp.1)
  have qr : q ≠ r := fun h => or'.2 (h ▸ hq.2)
  have qs : q ≠ s := fun h => os.1 (h ▸ hq.1)
  have qt : q ≠ t := fun h => ot.1 (h ▸ hq.1)
  have qu : q ≠ u := fun h => ou.1 (h ▸ hq.1)
  have rs : r ≠ s := fun h => os.1 (h ▸ hr.1)
  have rt : r ≠ t := fun h => ot.1 (h ▸ hr.1)
  have ru : r ≠ u := fun h => ou.1 (h ▸ hr.1)
  have st : s ≠ t := fun h => ot.2 (h ▸ hs.2)
  have su : s ≠ u := fun h => ou.2 (h ▸ hs.1)
  have tu : t ≠ u := fun h => ou.2 (h ▸ ht.1)
  refine type_pasch F huc p q r s t u ?_
    (triple_eq cA hp.1 hq.1 hr.1 pq pr qr ▸ hA) (triple_eq cB hp.2 hs.1 ht.1 ps pt st ▸ hB)
    (triple_eq cC hq.2 hs.2 hu'.1 qs qu su ▸ hC) (triple_eq cD hr.2 ht.2 hu'.2 rt ru tu ▸ hD)
  simp [pq, pr, ps, pt, pu, qr, qs, qt, qu, rs, rt, ru, st, su, tu]

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2.prove
