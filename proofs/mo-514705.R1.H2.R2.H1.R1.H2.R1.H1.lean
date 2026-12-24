import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Three distinct three-element members inside five points force an abundant coordinate.

Two of the triples share two points. This leaves four configurations. For each one an explicit
weight on the window has nonnegative excess on every union-closed trace stable under the three
triples. Each trace inequality is a two-case linear certificate.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H1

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

private lemma cert_sun (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force11 : ∀ i, v i ≤ v (i ||| 11))
    (force19 : ∀ i, v i ≤ v (i ||| 19)) :
    (0 : ℤ) ≤ (-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-12 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-6 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-8 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((8 : ℤ) * v 15 + ((-8 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((8 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((6 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((12 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) ≤ (-2 : ℤ) := by omega
  rcases bit 11 with hs | hs
  · have r0 : v 4 ≤ v 7 := force7 4
    have r1 : v 12 ≤ v 15 := force7 12
    have r2 : v 16 ≤ v 23 := force7 16
    have r3 : v 24 ≤ v 31 := force7 24
    have r4 : v 0 ≤ v 11 := force11 0
    have r5 : v 1 ≤ v 11 := force11 1
    have r6 : v 2 ≤ v 11 := force11 2
    have r7 : v 4 ≤ v 15 := force11 4
    have r8 : v 5 ≤ v 15 := force11 5
    have r9 : v 6 ≤ v 15 := force11 6
    have r10 : v 8 ≤ v 11 := force11 8
    have r11 : v 9 ≤ v 11 := force11 9
    have r12 : v 10 ≤ v 11 := force11 10
    have r13 : v 17 ≤ v 27 := force11 17
    have r14 : v 18 ≤ v 27 := force11 18
    have r15 : v 20 ≤ v 31 := force11 20
    have r16 : v 15 ≤ v 31 := force19 15
    have r17 : -v 13 ≤ 0 := low 13
    have r18 : -v 14 ≤ 0 := low 14
    have r19 : -v 19 ≤ 0 := low 19
    have r20 : -v 21 ≤ 0 := low 21
    have r21 : -v 22 ≤ 0 := low 22
    have r22 : -v 25 ≤ 0 := low 25
    have r23 : -v 26 ≤ 0 := low 26
    have r24 : -v 27 ≤ 0 := low 27
    have r25 : -v 29 ≤ 0 := low 29
    have r26 : -v 30 ≤ 0 := low 30
    have r27 : v 11 ≤ 0 := hs.le
    have hf : (0 : ℤ) ≤ (-2 : ℤ) := by
      linear_combination 1 * bad + 4 * r0 + 4 * r1 + 8 * r2 + 4 * r3 + 12 * r4 + 6 * r5 + 6 * r6 + 4 * r7 + 2 * r8 + 2 * r9 + 8 * r10 + 2 * r11 + 2 * r12 + 2 * r13 + 2 * r14 + 4 * r15 + 4 * r16 + 2 * r17 + 2 * r18 + 4 * r19 + 2 * r20 + 2 * r21 + 2 * r22 + 2 * r23 + 4 * r24 + 6 * r25 + 6 * r26 + 32 * r27
    omega
  · have r0 : v 0 ≤ v 7 := force7 0
    have r1 : v 11 ≤ v 15 := force7 11
    have r2 : v 16 ≤ v 23 := force7 16
    have r3 : v 19 ≤ v 23 := force7 19
    have r4 : v 27 ≤ v 31 := force7 27
    have r5 : v 0 ≤ v 19 := force19 0
    have r6 : v 1 ≤ v 19 := force19 1
    have r7 : v 4 ≤ v 23 := force19 4
    have r8 : v 11 ≤ v 27 := force19 11
    have r9 : v 1 + v 4 - v 5 ≤ 1 := join 1 4
    have r10 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
    have r11 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have r12 : v 5 + v 16 - v 21 ≤ 1 := join 5 16
    have r13 : v 10 + v 16 - v 26 ≤ 1 := join 10 16
    have r14 : v 12 + v 16 - v 28 ≤ 1 := join 12 16
    have r15 : v 4 + v 17 - v 21 ≤ 1 := join 4 17
    have r16 : v 12 + v 18 - v 30 ≤ 1 := join 12 18
    have r17 : v 1 + v 20 - v 21 ≤ 1 := join 1 20
    have r18 : v 2 + v 20 - v 22 ≤ 1 := join 2 20
    have r19 : v 8 + v 21 - v 29 ≤ 1 := join 8 21
    have r20 : v 1 + v 24 - v 25 ≤ 1 := join 1 24
    have r21 : v 2 + v 24 - v 26 ≤ 1 := join 2 24
    have r22 : v 4 + v 26 - v 30 ≤ 1 := join 4 26
    have r23 : v 2 + v 28 - v 30 ≤ 1 := join 2 28
    have r24 : v 8 ≤ 1 := high 8
    have r25 : -v 29 ≤ 0 := low 29
    have r26 : -v 11 ≤ -1 := by omega
    have hf : (0 : ℤ) ≤ (-2 : ℤ) := by
      linear_combination 3 * bad + 12 * r0 + 24 * r1 + 4 * r2 + 16 * r3 + 36 * r4 + 24 * r5 + 4 * r6 + 4 * r7 + 60 * r8 + 2 * r9 + 6 * r10 + 6 * r11 + 8 * r12 + 6 * r13 + 6 * r14 + 6 * r15 + 6 * r16 + 6 * r17 + 6 * r18 + 14 * r19 + 6 * r20 + 6 * r21 + 6 * r22 + 6 * r23 + 4 * r24 + 4 * r25 + 96 * r26
    omega

private lemma local_sun (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen11 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) ∈ D)
    (gen19 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (19 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![3, 3, 2, 2, 2] : Fin 5 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force11 : ∀ i, v i ≤ v (i ||| 11) := indicator_force D d du gen11
  have force19 : ∀ i, v i ≤ v (i ||| 19) := indicator_force D d du gen19
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 32,
      (∑ j, (![3, 3, 2, 2, 2] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-12, -6, -6, 0, -8, -2, -2, 4, -8, -2, -2, 4, -4, 2, 2, 8, -8, -2, -2, 4, -4, 2, 2, 8, -4, 2, 2, 8, 0, 6, 6, 12] : List ℤ).getD i 0 := by decide +kernel
  have hm : (List.range 32).map (fun i =>
      (∑ j, (![3, 3, 2, 2, 2] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i =>
        ([-12, -6, -6, 0, -8, -2, -2, 4, -8, -2, -2, 4, -4, 2, 2, 8, -8, -2, -2, 4, -4, 2, 2, 8, -4, 2, 2, 8, 0, 6, 6, 12] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_sun v bit join force7 force11 force19

private lemma type_sun {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (a b c d x : Fin m) (hn : [a, b, c, d, x].Nodup)
    (h7 : ({a, b, c} : Finset (Fin m)) ∈ F)
    (h11 : ({a, b, d} : Finset (Fin m)) ∈ F)
    (h19 : ({a, b, x} : Finset (Fin m)) ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  let e : Fin 5 ↪ Fin m := ⟨[a, b, c, d, x].get, List.nodup_iff_injective_get.mp hn⟩
  apply local_criterion F e (![3, 3, 2, 2, 2] : Fin 5 → ℤ) (by decide +kernel) (by decide +kernel) huc
  intro D closed gens
  apply local_sun D closed
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h7
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) = {0, 1, 3} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h11
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (19 : ℕ).testBit a.val)) = {0, 1, 4} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h19

private lemma cert_four (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force11 : ∀ i, v i ≤ v (i ||| 11))
    (force13 : ∀ i, v i ≤ v (i ||| 13)) :
    (0 : ℤ) ≤ (-4 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((4 : ℤ) * v 15 + 0))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-4 : ℤ) * v 0 + ((-2 : ℤ) * v 1 + ((-2 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-2 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((2 : ℤ) * v 7 + ((-2 : ℤ) * v 8 + ((0 : ℤ) * v 9 + ((0 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((0 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((4 : ℤ) * v 15 + 0))))))))))))))) ≤ (-2 : ℤ) := by omega
  have r0 : v 0 ≤ v 7 := force7 0
  have r1 : v 11 ≤ v 15 := force7 11
  have r2 : v 13 ≤ v 15 := force7 13
  have r3 : v 0 ≤ v 11 := force11 0
  have r4 : v 8 ≤ v 11 := force11 8
  have r5 : v 1 ≤ v 13 := force13 1
  have r6 : v 2 ≤ v 15 := force13 2
  have r7 : v 4 ≤ v 13 := force13 4
  have r8 : v 2 + v 4 - v 6 ≤ 1 := join 2 4
  have r9 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
  have r10 : -v 14 ≤ 0 := low 14
  have hf : (0 : ℤ) ≤ (-2 : ℤ) := by
    linear_combination 3 * bad + 6 * r0 + 4 * r1 + 4 * r2 + 6 * r3 + 4 * r4 + 6 * r5 + 4 * r6 + 4 * r7 + 2 * r8 + 2 * r9 + 4 * r10
  omega

private lemma local_four (D : Finset (Finset (Fin 4)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen11 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (11 : ℕ).testBit a.val)) ∈ D)
    (gen13 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 4 => (13 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![1, 1, 1, 1] : Fin 4 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 4) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 4
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force11 : ∀ i, v i ≤ v (i ||| 11) := indicator_force D d du gen11
  have force13 : ∀ i, v i ≤ v (i ||| 13) := indicator_force D d du gen13
  have all : ((List.range 16).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 16).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 16,
      (∑ j, (![1, 1, 1, 1] : Fin 4 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4] : List ℤ).getD i 0 := by decide +kernel
  have hm : (List.range 16).map (fun i =>
      (∑ j, (![1, 1, 1, 1] : Fin 4 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 16).map (fun i =>
        ([-4, -2, -2, 0, -2, 0, 0, 2, -2, 0, 0, 2, 0, 2, 2, 4] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_four v bit join force7 force11 force13

private lemma type_four {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (a b c d : Fin m) (hn : [a, b, c, d].Nodup)
    (h7 : ({a, b, c} : Finset (Fin m)) ∈ F)
    (h11 : ({a, b, d} : Finset (Fin m)) ∈ F)
    (h13 : ({a, c, d} : Finset (Fin m)) ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  let e : Fin 4 ↪ Fin m := ⟨[a, b, c, d].get, List.nodup_iff_injective_get.mp hn⟩
  apply local_criterion F e (![1, 1, 1, 1] : Fin 4 → ℤ) (by decide +kernel) (by decide +kernel) huc
  intro D closed gens
  apply local_four D closed
  · apply gens
    have hd : (univ.filter (fun a : Fin 4 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h7
  · apply gens
    have hd : (univ.filter (fun a : Fin 4 => (11 : ℕ).testBit a.val)) = {0, 1, 3} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h11
  · apply gens
    have hd : (univ.filter (fun a : Fin 4 => (13 : ℕ).testBit a.val)) = {0, 2, 3} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h13

private lemma cert_path (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force11 : ∀ i, v i ≤ v (i ||| 11))
    (force21 : ∀ i, v i ≤ v (i ||| 21)) :
    (0 : ℤ) ≤ (-14 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-14 : ℤ) * v 0 + ((-6 : ℤ) * v 1 + ((-8 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-8 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((-2 : ℤ) * v 6 + ((6 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-6 : ℤ) * v 24 + ((2 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((8 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((8 : ℤ) * v 29 + ((6 : ℤ) * v 30 + ((14 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) ≤ (-2 : ℤ) := by omega
  rcases bit 7 with hs | hs
  · have r0 : v 0 ≤ v 7 := force7 0
    have r1 : v 1 ≤ v 7 := force7 1
    have r2 : v 2 ≤ v 7 := force7 2
    have r3 : v 4 ≤ v 7 := force7 4
    have r4 : v 6 ≤ v 7 := force7 6
    have r5 : v 9 ≤ v 15 := force7 9
    have r6 : v 10 ≤ v 15 := force7 10
    have r7 : v 12 ≤ v 15 := force7 12
    have r8 : v 16 ≤ v 23 := force7 16
    have r9 : v 24 ≤ v 31 := force7 24
    have r10 : v 8 ≤ v 11 := force11 8
    have r11 : v 17 ≤ v 27 := force11 17
    have r12 : v 18 ≤ v 27 := force11 18
    have r13 : v 8 ≤ v 29 := force21 8
    have r14 : v 20 ≤ v 21 := force21 20
    have r15 : -v 13 ≤ 0 := low 13
    have r16 : -v 14 ≤ 0 := low 14
    have r17 : -v 19 ≤ 0 := low 19
    have r18 : -v 22 ≤ 0 := low 22
    have r19 : -v 25 ≤ 0 := low 25
    have r20 : -v 27 ≤ 0 := low 27
    have r21 : -v 29 ≤ 0 := low 29
    have r22 : -v 30 ≤ 0 := low 30
    have r23 : -v 31 ≤ 0 := low 31
    have r24 : v 7 ≤ 0 := hs.le
    have hf : (0 : ℤ) ≤ (-2 : ℤ) := by
      linear_combination 1 * bad + 14 * r0 + 6 * r1 + 8 * r2 + 8 * r3 + 2 * r4 + 2 * r5 + 4 * r6 + 4 * r7 + 10 * r8 + 6 * r9 + 4 * r10 + 2 * r11 + 4 * r12 + 6 * r13 + 4 * r14 + 4 * r15 + 2 * r16 + 4 * r17 + 2 * r18 + 2 * r19 + 2 * r20 + 2 * r21 + 6 * r22 + 8 * r23 + 32 * r24
    omega
  · have r0 : v 0 ≤ v 11 := force11 0
    have r1 : v 7 ≤ v 15 := force11 7
    have r2 : v 16 ≤ v 27 := force11 16
    have r3 : v 23 ≤ v 31 := force11 23
    have r4 : v 0 ≤ v 21 := force21 0
    have r5 : v 7 ≤ v 23 := force21 7
    have r6 : v 8 ≤ v 29 := force21 8
    have r7 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have r8 : v 1 + v 12 - v 13 ≤ 1 := join 1 12
    have r9 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
    have r10 : v 6 + v 16 - v 22 ≤ 1 := join 6 16
    have r11 : v 2 + v 17 - v 19 ≤ 1 := join 2 17
    have r12 : v 1 + v 18 - v 19 ≤ 1 := join 1 18
    have r13 : v 8 + v 18 - v 26 ≤ 1 := join 8 18
    have r14 : v 10 + v 20 - v 30 ≤ 1 := join 10 20
    have r15 : v 1 + v 24 - v 25 ≤ 1 := join 1 24
    have r16 : v 4 + v 26 - v 30 ≤ 1 := join 4 26
    have r17 : v 0 ≤ 1 := high 0
    have r18 : v 2 ≤ 1 := high 2
    have r19 : v 4 ≤ 1 := high 4
    have r20 : v 24 ≤ 1 := high 24
    have r21 : -v 7 ≤ -1 := by omega
    have hf : (0 : ℤ) ≤ (-2 : ℤ) := by
      linear_combination 1 * bad + 4 * r0 + 10 * r1 + 8 * r2 + 14 * r3 + 4 * r4 + 24 * r5 + 8 * r6 + 2 * r7 + 2 * r8 + 2 * r9 + 2 * r10 + 2 * r11 + 2 * r12 + 2 * r13 + 4 * r14 + 2 * r15 + 2 * r16 + 6 * r17 + 4 * r18 + 4 * r19 + 4 * r20 + 40 * r21
    omega

private lemma local_path (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen11 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) ∈ D)
    (gen21 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (21 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![4, 3, 3, 2, 2] : Fin 5 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force11 : ∀ i, v i ≤ v (i ||| 11) := indicator_force D d du gen11
  have force21 : ∀ i, v i ≤ v (i ||| 21) := indicator_force D d du gen21
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 32,
      (∑ j, (![4, 3, 3, 2, 2] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-14, -6, -8, 0, -8, 0, -2, 6, -10, -2, -4, 4, -4, 4, 2, 10, -10, -2, -4, 4, -4, 4, 2, 10, -6, 2, 0, 8, 0, 8, 6, 14] : List ℤ).getD i 0 := by decide +kernel
  have hm : (List.range 32).map (fun i =>
      (∑ j, (![4, 3, 3, 2, 2] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i =>
        ([-14, -6, -8, 0, -8, 0, -2, 6, -10, -2, -4, 4, -4, 4, 2, 10, -10, -2, -4, 4, -4, 4, 2, 10, -6, 2, 0, 8, 0, 8, 6, 14] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_path v bit join force7 force11 force21

private lemma type_path {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (a b c d x : Fin m) (hn : [a, b, c, d, x].Nodup)
    (h7 : ({a, b, c} : Finset (Fin m)) ∈ F)
    (h11 : ({a, b, d} : Finset (Fin m)) ∈ F)
    (h21 : ({a, c, x} : Finset (Fin m)) ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  let e : Fin 5 ↪ Fin m := ⟨[a, b, c, d, x].get, List.nodup_iff_injective_get.mp hn⟩
  apply local_criterion F e (![4, 3, 3, 2, 2] : Fin 5 → ℤ) (by decide +kernel) (by decide +kernel) huc
  intro D closed gens
  apply local_path D closed
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h7
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) = {0, 1, 3} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h11
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (21 : ℕ).testBit a.val)) = {0, 2, 4} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h21

private lemma cert_cap (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force11 : ∀ i, v i ≤ v (i ||| 11))
    (force28 : ∀ i, v i ≤ v (i ||| 28)) :
    (0 : ℤ) ≤ (-9 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((7 : ℤ) * v 15 + ((-7 : ℤ) * v 16 + ((-3 : ℤ) * v 17 + ((-3 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-3 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((5 : ℤ) * v 23 + ((-3 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((5 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((5 : ℤ) * v 29 + ((5 : ℤ) * v 30 + ((9 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-9 : ℤ) * v 0 + ((-5 : ℤ) * v 1 + ((-5 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-5 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((3 : ℤ) * v 7 + ((-5 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((3 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((3 : ℤ) * v 13 + ((3 : ℤ) * v 14 + ((7 : ℤ) * v 15 + ((-7 : ℤ) * v 16 + ((-3 : ℤ) * v 17 + ((-3 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-3 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((5 : ℤ) * v 23 + ((-3 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((5 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((5 : ℤ) * v 29 + ((5 : ℤ) * v 30 + ((9 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) ≤ (-1 : ℤ) := by omega
  rcases bit 7 with hs | hs
  · have r0 : v 0 ≤ v 7 := force7 0
    have r1 : v 1 ≤ v 7 := force7 1
    have r2 : v 2 ≤ v 7 := force7 2
    have r3 : v 3 ≤ v 7 := force7 3
    have r4 : v 4 ≤ v 7 := force7 4
    have r5 : v 5 ≤ v 7 := force7 5
    have r6 : v 6 ≤ v 7 := force7 6
    have r7 : v 8 ≤ v 15 := force7 8
    have r8 : v 9 ≤ v 15 := force7 9
    have r9 : v 10 ≤ v 15 := force7 10
    have r10 : v 16 ≤ v 23 := force7 16
    have r11 : v 18 ≤ v 23 := force7 18
    have r12 : v 24 ≤ v 31 := force7 24
    have r13 : v 16 ≤ v 27 := force11 16
    have r14 : v 20 ≤ v 31 := force11 20
    have r15 : v 12 ≤ v 28 := force28 12
    have r16 : v 17 ≤ v 29 := force28 17
    have r17 : -v 11 ≤ 0 := low 11
    have r18 : -v 13 ≤ 0 := low 13
    have r19 : -v 14 ≤ 0 := low 14
    have r20 : -v 19 ≤ 0 := low 19
    have r21 : -v 21 ≤ 0 := low 21
    have r22 : -v 22 ≤ 0 := low 22
    have r23 : -v 25 ≤ 0 := low 25
    have r24 : -v 26 ≤ 0 := low 26
    have r25 : -v 29 ≤ 0 := low 29
    have r26 : -v 30 ≤ 0 := low 30
    have r27 : -v 31 ≤ 0 := low 31
    have r28 : v 7 ≤ 0 := hs.le
    have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination 1 * bad + 9 * r0 + 5 * r1 + 5 * r2 + 1 * r3 + 5 * r4 + 1 * r5 + 1 * r6 + 5 * r7 + 1 * r8 + 1 * r9 + 2 * r10 + 3 * r11 + 3 * r12 + 5 * r13 + 3 * r14 + 1 * r15 + 3 * r16 + 3 * r17 + 3 * r18 + 3 * r19 + 1 * r20 + 1 * r21 + 1 * r22 + 1 * r23 + 1 * r24 + 2 * r25 + 5 * r26 + 3 * r27 + 24 * r28
    omega
  · have r0 : v 16 ≤ v 23 := force7 16
    have r1 : v 20 ≤ v 23 := force7 20
    have r2 : v 0 ≤ v 11 := force11 0
    have r3 : v 7 ≤ v 15 := force11 7
    have r4 : v 16 ≤ v 27 := force11 16
    have r5 : v 24 ≤ v 27 := force11 24
    have r6 : v 0 ≤ v 28 := force28 0
    have r7 : v 1 ≤ v 29 := force28 1
    have r8 : v 2 ≤ v 30 := force28 2
    have r9 : v 7 ≤ v 31 := force28 7
    have r10 : v 17 ≤ v 29 := force28 17
    have r11 : v 18 ≤ v 30 := force28 18
    have r12 : v 1 + v 4 - v 5 ≤ 1 := join 1 4
    have r13 : v 2 + v 4 - v 6 ≤ 1 := join 2 4
    have r14 : v 5 + v 8 - v 13 ≤ 1 := join 5 8
    have r15 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
    have r16 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
    have r17 : v 4 + v 10 - v 14 ≤ 1 := join 4 10
    have r18 : v 3 + v 16 - v 19 ≤ 1 := join 3 16
    have r19 : v 4 + v 17 - v 21 ≤ 1 := join 4 17
    have r20 : v 12 + v 17 - v 29 ≤ 1 := join 12 17
    have r21 : v 8 + v 18 - v 26 ≤ 1 := join 8 18
    have r22 : v 2 + v 20 - v 22 ≤ 1 := join 2 20
    have r23 : v 1 + v 24 - v 25 ≤ 1 := join 1 24
    have r24 : v 0 ≤ 1 := high 0
    have r25 : -v 7 ≤ -1 := by omega
    have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination 1 * bad + 3 * r0 + 2 * r1 + 3 * r2 + 7 * r3 + 3 * r4 + 2 * r5 + 1 * r6 + 3 * r7 + 3 * r8 + 9 * r9 + 1 * r10 + 2 * r11 + 1 * r12 + 1 * r13 + 2 * r14 + 2 * r15 + 1 * r16 + 1 * r17 + 1 * r18 + 1 * r19 + 1 * r20 + 1 * r21 + 1 * r22 + 1 * r23 + 5 * r24 + 19 * r25
    omega

private lemma local_cap (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen11 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) ∈ D)
    (gen28 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (28 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![2, 2, 2, 2, 1] : Fin 5 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force11 : ∀ i, v i ≤ v (i ||| 11) := indicator_force D d du gen11
  have force28 : ∀ i, v i ≤ v (i ||| 28) := indicator_force D d du gen28
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 32,
      (∑ j, (![2, 2, 2, 2, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-9, -5, -5, -1, -5, -1, -1, 3, -5, -1, -1, 3, -1, 3, 3, 7, -7, -3, -3, 1, -3, 1, 1, 5, -3, 1, 1, 5, 1, 5, 5, 9] : List ℤ).getD i 0 := by decide +kernel
  have hm : (List.range 32).map (fun i =>
      (∑ j, (![2, 2, 2, 2, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i =>
        ([-9, -5, -5, -1, -5, -1, -1, 3, -5, -1, -1, 3, -1, 3, 3, 7, -7, -3, -3, 1, -3, 1, 1, 5, -3, 1, 1, 5, 1, 5, 5, 9] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_cap v bit join force7 force11 force28

private lemma type_cap {m : ℕ} (F : Finset (Finset (Fin m)))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (a b c d x : Fin m) (hn : [a, b, c, d, x].Nodup)
    (h7 : ({a, b, c} : Finset (Fin m)) ∈ F)
    (h11 : ({a, b, d} : Finset (Fin m)) ∈ F)
    (h28 : ({c, d, x} : Finset (Fin m)) ∈ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  let e : Fin 5 ↪ Fin m := ⟨[a, b, c, d, x].get, List.nodup_iff_injective_get.mp hn⟩
  apply local_criterion F e (![2, 2, 2, 2, 1] : Fin 5 → ℤ) (by decide +kernel) (by decide +kernel) huc
  intro D closed gens
  apply local_cap D closed
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h7
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (11 : ℕ).testBit a.val)) = {0, 1, 3} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h11
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (28 : ℕ).testBit a.val)) = {2, 3, 4} := by decide +kernel
    rw [hd, map_insert, map_insert, map_singleton]
    exact h28

/-- The configurations in which `A` and `B` share two points. -/
private lemma shared {m : ℕ} (F : Finset (Finset (Fin m))) (A B C : Finset (Fin m))
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (cA : A.card = 3) (cB : B.card = 3) (cC : C.card = 3)
    (hAC : A ≠ C) (hBC : B ≠ C) (hu : (A ∪ B ∪ C).card ≤ 5) (hi : (A ∩ B).card = 2) :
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
  rw [mem_inter] at ma mb
  rw [mem_sdiff] at mc md
  have hac : a ≠ c := fun h => mc.2 (h ▸ ma.2)
  have hbc : b ≠ c := fun h => mc.2 (h ▸ mb.2)
  have had : a ≠ d := fun h => md.2 (h ▸ ma.1)
  have hbd : b ≠ d := fun h => md.2 (h ▸ mb.1)
  have hcd : c ≠ d := fun h => md.2 (h ▸ mc.1)
  have eA : A = {a, b, c} := (eq_of_subset_of_card_le
    (by intro t; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl); exacts [ma.1, mb.1, mc.1])
    (by rw [cA, card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩])).symm
  have eB : B = {a, b, d} := (eq_of_subset_of_card_le
    (by intro t; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl); exacts [ma.2, mb.2, md.1])
    (by rw [cB, card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩])).symm
  clear ma mb mc md hc hd hI e1 e2 hi
  subst eA eB
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin m), Q = {a, b, c, d} := ⟨_, rfl⟩
  have cQ : Q.card = 4 := by
    rw [hQ]
    simp [hab, hac, had, hbc, hbd, hcd]
  have memQ (t : Fin m) : t ∈ Q ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by rw [hQ]; simp
  have eU : ({a, b, c} ∪ {a, b, d} ∪ C : Finset (Fin m)) = Q ∪ (C \ Q) := by
    ext t
    simp only [mem_union, mem_sdiff, memQ, mem_insert, mem_singleton]
    tauto
  rw [eU, card_union_of_disjoint disjoint_sdiff, cQ] at hu
  have split := card_sdiff_add_card_inter C Q
  rcases Nat.lt_or_ge 0 (C \ Q).card with hpos | hz
  · obtain ⟨x, hx⟩ := card_eq_one.mp (show (C \ Q).card = 1 by omega)
    obtain ⟨y, z, hyz, hI⟩ := card_eq_two.mp (show (C ∩ Q).card = 2 by omega)
    have mx : x ∈ C \ Q := by rw [hx]; simp
    have hxQ := (mem_sdiff.mp mx).2
    rw [memQ] at hxQ
    push Not at hxQ
    obtain ⟨xa, xb, xc, xd⟩ := hxQ
    have eC : C = {y, z, x} := by
      rw [← sdiff_union_inter C Q, hx, hI]
      ext t
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    have my : y ∈ Q := (mem_inter.mp (show y ∈ C ∩ Q by rw [hI]; simp)).2
    have mz : z ∈ Q := (mem_inter.mp (show z ∈ C ∩ Q by rw [hI]; simp)).2
    rw [memQ] at my mz
    have sw (p q r : Fin m) : ({p, q, r} : Finset (Fin m)) = {q, p, r} := insert_comm p q {r}
    have n1 : [a, b, c, d, x].Nodup := by
      simp [hab, hac, had, hbc, hbd, hcd, xa.symm, xb.symm, xc.symm, xd.symm]
    have n2 : [b, a, c, d, x].Nodup := by
      simp [hab.symm, hac, had, hbc, hbd, hcd, xa.symm, xb.symm, xc.symm, xd.symm]
    have n3 : [a, b, d, c, x].Nodup := by
      simp [hab, hac, had, hbc, hbd, hcd.symm, xa.symm, xb.symm, xc.symm, xd.symm]
    have n4 : [b, a, d, c, x].Nodup := by
      simp [hab.symm, hac, had, hbc, hbd, hcd.symm, xa.symm, xb.symm, xc.symm, xd.symm]
    have hA' : ({b, a, c} : Finset (Fin m)) ∈ F := sw a b c ▸ hA
    have hB' : ({b, a, d} : Finset (Fin m)) ∈ F := sw a b d ▸ hB
    have hC1 : ({y, z, x} : Finset (Fin m)) ∈ F := eC ▸ hC
    have hC2 : ({z, y, x} : Finset (Fin m)) ∈ F := sw y z x ▸ hC1
    clear eC hI hx mx split eU hu cC hC hAC hBC
    rcases my with rfl | rfl | rfl | rfl <;> rcases mz with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hyz
      | exact type_sun F huc _ _ _ _ _ n1 hA hB hC1
      | exact type_sun F huc _ _ _ _ _ n1 hA hB hC2
      | exact type_cap F huc _ _ _ _ _ n1 hA hB hC1
      | exact type_cap F huc _ _ _ _ _ n1 hA hB hC2
      | exact type_path F huc _ _ _ _ _ n1 hA hB hC1
      | exact type_path F huc _ _ _ _ _ n1 hA hB hC2
      | exact type_path F huc _ _ _ _ _ n2 hA' hB' hC1
      | exact type_path F huc _ _ _ _ _ n2 hA' hB' hC2
      | exact type_path F huc _ _ _ _ _ n3 hB hA hC1
      | exact type_path F huc _ _ _ _ _ n3 hB hA hC2
      | exact type_path F huc _ _ _ _ _ n4 hB' hA' hC1
      | exact type_path F huc _ _ _ _ _ n4 hB' hA' hC2
  · have hsub : C ⊆ Q := by
      rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]
      omega
    have h1 : (Q \ C).card = 1 := by rw [card_sdiff_of_subset hsub]; omega
    obtain ⟨t, ht⟩ := card_eq_one.mp h1
    have mt : t ∈ Q := (mem_sdiff.mp (show t ∈ Q \ C by rw [ht]; simp)).1
    have eC : C = Q \ {t} := by rw [← ht, Finset.sdiff_sdiff_eq_self hsub]
    rw [memQ] at mt
    rcases mt with rfl | rfl | rfl | rfl
    · have e : C = {b, c, d} := by
        rw [eC]
        ext s
        simp only [mem_sdiff, memQ, mem_insert, mem_singleton]
        constructor
        · tauto
        · rintro (rfl | rfl | rfl)
          exacts [⟨by tauto, hab.symm⟩, ⟨by tauto, hac.symm⟩, ⟨by tauto, had.symm⟩]
      refine type_four F huc b t c d ?_ (by rw [insert_comm]; exact hA)
        (by rw [insert_comm]; exact hB) (e ▸ hC)
      simp [hab.symm, hac, had, hbc, hbd, hcd]
    · have e : C = {a, c, d} := by
        rw [eC]
        ext s
        simp only [mem_sdiff, memQ, mem_insert, mem_singleton]
        constructor
        · tauto
        · rintro (rfl | rfl | rfl)
          exacts [⟨by tauto, hab⟩, ⟨by tauto, hbc.symm⟩, ⟨by tauto, hbd.symm⟩]
      refine type_four F huc a t c d ?_ hA hB (e ▸ hC)
      simp [hab, hac, had, hbc, hbd, hcd]
    · refine absurd (Eq.symm ?_) hBC
      rw [eC]
      ext s
      simp only [mem_sdiff, memQ, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl)
        exacts [⟨by tauto, hac⟩, ⟨by tauto, hbc⟩, ⟨by tauto, hcd.symm⟩]
    · refine absurd (Eq.symm ?_) hAC
      rw [eC]
      ext s
      simp only [mem_sdiff, memQ, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl | rfl)
        exacts [⟨by tauto, had⟩, ⟨by tauto, hbd⟩, ⟨by tauto, hcd⟩]

private lemma inter_le_two {m : ℕ} {A B : Finset (Fin m)} (cA : A.card = 3) (cB : B.card = 3)
    (h : A ≠ B) : (A ∩ B).card ≤ 2 := by
  by_contra! hlt
  have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h (h1.symm.trans h2)

lemma prove : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  intro m F A B C huc hA hB hC cA cB cC hAB hAC hBC hu
  have i1 := inter_le_two cA cB hAB
  have i2 := inter_le_two cA cC hAC
  have i3 := inter_le_two cB cC hBC
  by_cases h1 : (A ∩ B).card = 2
  · exact shared F A B C huc hA hB hC cA cB cC hAC hBC hu h1
  by_cases h2 : (A ∩ C).card = 2
  · exact shared F A C B huc hA hC hB cA cC cB hAB hBC.symm (by rwa [union_right_comm]) h2
  by_cases h3 : (B ∩ C).card = 2
  · refine shared F B C A huc hB hC hA cB cC cA hAB.symm hAC.symm ?_ h3
    rwa [union_comm (B ∪ C) A, ← union_assoc]
  exfalso
  have u1 := card_union_add_card_inter A B
  have u2 := card_union_add_card_inter (A ∪ B) C
  have u3 : ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  omega

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H1.prove
