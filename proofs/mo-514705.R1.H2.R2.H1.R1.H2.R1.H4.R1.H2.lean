import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Five-point four-uniform completeness FC(4, 5) = 5, mixed triple-coatom completeness, and
intersecting-triple symmetric-difference obstruction for union-closed families
(mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H2).

Each five-point configuration is proved via the fiberwise local weight criterion on Fin 5 with an
explicit integer Farkas linear combination certificate over the 32-element Boolean lattice.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H2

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

private def pull {n c : ℕ} (e : Fin c ↪ Fin n) (X : Finset (Fin n)) : Finset (Fin c) :=
  univ.filter (fun i => e i ∈ X)

private lemma mem_pull {n c : ℕ} (e : Fin c ↪ Fin n) (X : Finset (Fin n)) (i : Fin c) :
    i ∈ pull e X ↔ e i ∈ X := by simp [pull]

private lemma score_sum {n c : ℕ} (F : Finset (Finset (Fin n))) (e : Fin c ↪ Fin n)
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

private lemma local_criterion {n c : ℕ} (F : Finset (Finset (Fin n))) (e : Fin c ↪ Fin n)
    (w : Fin c → ℤ) (hw0 : ∀ i, 0 ≤ w i) (hwp : 0 < ∑ i, w i)
    (huc : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (loc : ∀ D : Finset (Finset (Fin c)), (∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D) →
      (∀ H : Finset (Fin c), H.map e ∈ F → ∀ U ∈ D, U ∪ H ∈ D) →
      0 ≤ ∑ U ∈ D, ∑ i, w i * (if i ∈ U then (1 : ℤ) else -1)) :
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n), B = univ.map e := ⟨_, rfl⟩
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

private lemma cert_fc45 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force30 : ∀ i, v i ≤ v (i ||| 30))
    (force29 : ∀ i, v i ≤ v (i ||| 29))
    (force27 : ∀ i, v i ≤ v (i ||| 27))
    (force23 : ∀ i, v i ≤ v (i ||| 23))
    (force15 : ∀ i, v i ≤ v (i ||| 15)) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((3 : ℤ) * v 15 + ((-3 : ℤ) * v 16 + ((-1 : ℤ) * v 17 + ((-1 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-1 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((3 : ℤ) * v 23 + ((-1 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((3 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((3 : ℤ) * v 29 + ((3 : ℤ) * v 30 + ((5 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-5 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((3 : ℤ) * v 15 + ((-3 : ℤ) * v 16 + ((-1 : ℤ) * v 17 + ((-1 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-1 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((3 : ℤ) * v 23 + ((-1 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((3 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((3 : ℤ) * v 29 + ((3 : ℤ) * v 30 + ((5 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) ≤ (-1 : ℤ) := by omega
  rcases bit 31 with h31 | h31
  · have r0 : -v 7 ≤ 0 := low 7
    have r1 : -v 11 ≤ 0 := low 11
    have r2 : -v 13 ≤ 0 := low 13
    have r3 : -v 14 ≤ 0 := low 14
    have r4 : -v 19 ≤ 0 := low 19
    have r5 : -v 21 ≤ 0 := low 21
    have r6 : -v 22 ≤ 0 := low 22
    have r7 : -v 25 ≤ 0 := low 25
    have r8 : -v 26 ≤ 0 := low 26
    have r9 : -v 28 ≤ 0 := low 28
    have r10 : v 31 ≤ 0 := by omega
    have r11 : v 0 ≤ v 30 := force30 0
    have r12 : v 1 ≤ v 31 := force30 1
    have r13 : v 3 ≤ v 31 := force30 3
    have r14 : v 8 ≤ v 30 := force30 8
    have r15 : v 9 ≤ v 31 := force30 9
    have r16 : v 6 ≤ v 31 := force29 6
    have r17 : v 8 ≤ v 29 := force29 8
    have r18 : v 10 ≤ v 31 := force29 10
    have r19 : v 12 ≤ v 29 := force29 12
    have r20 : v 17 ≤ v 29 := force29 17
    have r21 : v 18 ≤ v 31 := force29 18
    have r22 : v 0 ≤ v 27 := force27 0
    have r23 : v 4 ≤ v 31 := force27 4
    have r24 : v 20 ≤ v 31 := force27 20
    have r25 : v 2 ≤ v 23 := force23 2
    have r26 : v 8 ≤ v 31 := force23 8
    have r27 : v 24 ≤ v 31 := force23 24
    have r28 : v 1 ≤ v 15 := force15 1
    have r29 : v 5 ≤ v 15 := force15 5
    have r30 : v 16 ≤ v 31 := force15 16
    have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination 1 * bad + 1 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4 + 1 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 10 * r10 + 2 * r11 + 1 * r12 + 1 * r13 + 1 * r14 + 1 * r15 + 1 * r16 + 1 * r17 + 1 * r18 + 1 * r19 + 1 * r20 + 1 * r21 + 3 * r22 + 3 * r23 + 1 * r24 + 3 * r25 + 1 * r26 + 1 * r27 + 2 * r28 + 1 * r29 + 3 * r30
    omega
  · rcases bit 0 with hs | hs
    · have r0 : v 0 ≤ 0 := by omega
      have r1 : -v 11 ≤ 0 := low 11
      have r2 : -v 13 ≤ 0 := low 13
      have r3 : -v 21 ≤ 0 := low 21
      have r4 : -v 22 ≤ 0 := low 22
      have r5 : -v 28 ≤ 0 := low 28
      have r6 : -v 31 ≤ -1 := by omega
      have r7 : v 4 ≤ v 30 := force30 4
      have r8 : v 8 ≤ v 30 := force30 8
      have r9 : v 16 ≤ v 29 := force29 16
      have r10 : v 20 ≤ v 29 := force29 20
      have r11 : v 24 ≤ v 29 := force29 24
      have r12 : v 1 ≤ v 27 := force27 1
      have r13 : v 9 ≤ v 27 := force27 9
      have r14 : v 18 ≤ v 27 := force27 18
      have r15 : v 2 ≤ v 23 := force23 2
      have r16 : v 4 ≤ v 23 := force23 4
      have r17 : v 1 ≤ v 15 := force15 1
      have r18 : v 2 ≤ v 15 := force15 2
      have r19 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
      have r20 : v 3 + v 16 - v 19 ≤ 1 := join 3 16
      have r21 : v 5 + v 6 - v 7 ≤ 1 := join 5 6
      have r22 : v 8 + v 17 - v 25 ≤ 1 := join 8 17
      have r23 : v 10 + v 16 - v 26 ≤ 1 := join 10 16
      have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
        linear_combination 1 * bad + 5 * r0 + 1 * r1 + 1 * r2 + 1 * r3 + 1 * r4 + 1 * r5 + 5 * r6 + 1 * r7 + 2 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 1 * r12 + 1 * r13 + 1 * r14 + 1 * r15 + 2 * r16 + 2 * r17 + 1 * r18 + 1 * r19 + 1 * r20 + 1 * r21 + 1 * r22 + 1 * r23
      omega
    · have r0 : -v 0 ≤ -1 := by omega
      have r1 : -v 31 ≤ -1 := by omega
      have r2 : v 0 ≤ v 30 := force30 0
      have r3 : v 0 ≤ v 29 := force29 0
      have r4 : v 16 ≤ v 29 := force29 16
      have r5 : v 0 ≤ v 27 := force27 0
      have r6 : v 0 ≤ v 23 := force23 0
      have r7 : v 2 ≤ v 23 := force23 2
      have r8 : v 4 ≤ v 23 := force23 4
      have r9 : v 0 ≤ v 15 := force15 0
      have r10 : v 1 ≤ v 15 := force15 1
      have r11 : v 8 ≤ v 15 := force15 8
      have r12 : v 1 + v 18 - v 19 ≤ 1 := join 1 18
      have r13 : v 1 + v 20 - v 21 ≤ 1 := join 1 20
      have r14 : v 2 + v 9 - v 11 ≤ 1 := join 2 9
      have r15 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
      have r16 : v 3 + v 4 - v 7 ≤ 1 := join 3 4
      have r17 : v 4 + v 24 - v 28 ≤ 1 := join 4 24
      have r18 : v 5 + v 8 - v 13 ≤ 1 := join 5 8
      have r19 : v 6 + v 16 - v 22 ≤ 1 := join 6 16
      have r20 : v 8 + v 17 - v 25 ≤ 1 := join 8 17
      have r21 : v 10 + v 16 - v 26 ≤ 1 := join 10 16
      have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
        linear_combination 1 * bad + 5 * r0 + 5 * r1 + 3 * r2 + 2 * r3 + 1 * r4 + 3 * r5 + 1 * r6 + 1 * r7 + 1 * r8 + 1 * r9 + 1 * r10 + 1 * r11 + 1 * r12 + 1 * r13 + 1 * r14 + 1 * r15 + 1 * r16 + 1 * r17 + 1 * r18 + 1 * r19 + 1 * r20 + 1 * r21
      omega

private lemma local_fc45 (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen30 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) ∈ D)
    (gen29 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (29 : ℕ).testBit a.val)) ∈ D)
    (gen27 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (27 : ℕ).testBit a.val)) ∈ D)
    (gen23 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (23 : ℕ).testBit a.val)) ∈ D)
    (gen15 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![1, 1, 1, 1, 1] : Fin 5 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force30 : ∀ i, v i ≤ v (i ||| 30) := indicator_force D d du gen30
  have force29 : ∀ i, v i ≤ v (i ||| 29) := indicator_force D d du gen29
  have force27 : ∀ i, v i ≤ v (i ||| 27) := indicator_force D d du gen27
  have force23 : ∀ i, v i ≤ v (i ||| 23) := indicator_force D d du gen23
  have force15 : ∀ i, v i ≤ v (i ||| 15) := indicator_force D d du gen15
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 32,
      (∑ j, (![1, 1, 1, 1, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-5, -3, -3, -1, -3, -1, -1, 1, -3, -1, -1, 1, -1, 1, 1, 3,
        -3, -1, -1, 1, -1, 1, 1, 3, -1, 1, 1, 3, 1, 3, 3, 5] : List ℤ).getD i 0 := by
    decide +kernel
  have hm : (List.range 32).map (fun i =>
      (∑ j, (![1, 1, 1, 1, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i =>
        ([-5, -3, -3, -1, -3, -1, -1, 1, -3, -1, -1, 1, -1, 1, 1, 3,
          -3, -1, -1, 1, -1, 1, 1, 3, -1, 1, 1, 3, 1, 3, 3, 5] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_fc45 v bit join force30 force29 force27 force23 force15

private lemma cert_triple_coatoms (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force30 : ∀ i, v i ≤ v (i ||| 30))
    (force29 : ∀ i, v i ≤ v (i ||| 29))
    (force27 : ∀ i, v i ≤ v (i ||| 27)) :
    (0 : ℤ) ≤ (-8 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((8 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-8 : ℤ) * v 0 + ((-4 : ℤ) * v 1 + ((-4 : ℤ) * v 2 + ((0 : ℤ) * v 3 + ((-4 : ℤ) * v 4 + ((0 : ℤ) * v 5 + ((0 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-6 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-2 : ℤ) * v 10 + ((2 : ℤ) * v 11 + ((-2 : ℤ) * v 12 + ((2 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((6 : ℤ) * v 15 + ((-6 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-2 : ℤ) * v 18 + ((2 : ℤ) * v 19 + ((-2 : ℤ) * v 20 + ((2 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((6 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((0 : ℤ) * v 25 + ((0 : ℤ) * v 26 + ((4 : ℤ) * v 27 + ((0 : ℤ) * v 28 + ((4 : ℤ) * v 29 + ((4 : ℤ) * v 30 + ((8 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) ≤ (-1 : ℤ) := by omega
  rcases bit 31 with h31 | h31
  · have r0 : -v 11 ≤ 0 := low 11
    have r1 : -v 13 ≤ 0 := low 13
    have r2 : -v 14 ≤ 0 := low 14
    have r3 : -v 19 ≤ 0 := low 19
    have r4 : -v 21 ≤ 0 := low 21
    have r5 : -v 22 ≤ 0 := low 22
    have r6 : v 31 ≤ 0 := by omega
    have r7 : v 1 ≤ v 7 := force7 1
    have r8 : v 4 ≤ v 7 := force7 4
    have r9 : v 8 ≤ v 15 := force7 8
    have r10 : v 16 ≤ v 23 := force7 16
    have r11 : v 24 ≤ v 31 := force7 24
    have r12 : v 0 ≤ v 30 := force30 0
    have r13 : v 1 ≤ v 31 := force30 1
    have r14 : v 4 ≤ v 30 := force30 4
    have r15 : v 9 ≤ v 31 := force30 9
    have r16 : v 0 ≤ v 29 := force29 0
    have r17 : v 2 ≤ v 31 := force29 2
    have r18 : v 10 ≤ v 31 := force29 10
    have r19 : v 18 ≤ v 31 := force29 18
    have r20 : v 0 ≤ v 27 := force27 0
    have r21 : v 12 ≤ v 31 := force27 12
    have r22 : v 17 ≤ v 27 := force27 17
    have r23 : v 20 ≤ v 31 := force27 20
    have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination 1 * bad + 2 * r0 + 2 * r1 + 2 * r2 + 2 * r3 + 2 * r4 + 2 * r5 + 12 * r6 + 2 * r7 + 2 * r8 + 6 * r9 + 6 * r10 + 4 * r11 + 2 * r12 + 2 * r13 + 2 * r14 + 2 * r15 + 4 * r16 + 4 * r17 + 2 * r18 + 2 * r19 + 2 * r20 + 2 * r21 + 2 * r22 + 2 * r23
    omega
  · rcases bit 0 with hs | hs
    · have r0 : v 0 ≤ 0 := by omega
      have r1 : -v 14 ≤ 0 := low 14
      have r2 : -v 19 ≤ 0 := low 19
      have r3 : -v 22 ≤ 0 := low 22
      have r4 : -v 31 ≤ -1 := by omega
      have r5 : v 1 ≤ v 7 := force7 1
      have r6 : v 2 ≤ v 7 := force7 2
      have r7 : v 8 ≤ v 15 := force7 8
      have r8 : v 16 ≤ v 23 := force7 16
      have r9 : v 18 ≤ v 23 := force7 18
      have r10 : v 20 ≤ v 23 := force7 20
      have r11 : v 2 ≤ v 30 := force30 2
      have r12 : v 16 ≤ v 30 := force30 16
      have r13 : v 12 ≤ v 29 := force29 12
      have r14 : v 16 ≤ v 29 := force29 16
      have r15 : v 24 ≤ v 27 := force27 24
      have r16 : v 1 + v 10 - v 11 ≤ 1 := join 1 10
      have r17 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
      have r18 : v 4 + v 17 - v 21 ≤ 1 := join 4 17
      have hf : (0 : ℤ) ≤ (-3 : ℤ) := by
        linear_combination 1 * bad + 8 * r0 + 2 * r1 + 2 * r2 + 2 * r3 + 8 * r4 + 2 * r5 + 2 * r6 + 6 * r7 + 2 * r8 + 2 * r9 + 2 * r10 + 2 * r11 + 2 * r12 + 2 * r13 + 2 * r14 + 4 * r15 + 2 * r16 + 2 * r17 + 2 * r18
      omega
    · have r0 : -v 0 ≤ -1 := by omega
      have r1 : -v 31 ≤ -1 := by omega
      have r2 : v 0 ≤ v 7 := force7 0
      have r3 : v 8 ≤ v 15 := force7 8
      have r4 : v 16 ≤ v 23 := force7 16
      have r5 : v 0 ≤ v 30 := force30 0
      have r6 : v 0 ≤ v 29 := force29 0
      have r7 : v 24 ≤ v 27 := force27 24
      have r8 : v 1 + v 10 - v 11 ≤ 1 := join 1 10
      have r9 : v 1 + v 20 - v 21 ≤ 1 := join 1 20
      have r10 : v 2 + v 12 - v 14 ≤ 1 := join 2 12
      have r11 : v 2 + v 17 - v 19 ≤ 1 := join 2 17
      have r12 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
      have r13 : v 4 + v 18 - v 22 ≤ 1 := join 4 18
      have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
        linear_combination 1 * bad + 4 * r0 + 8 * r1 + 4 * r2 + 6 * r3 + 6 * r4 + 4 * r5 + 4 * r6 + 4 * r7 + 2 * r8 + 2 * r9 + 2 * r10 + 2 * r11 + 2 * r12 + 2 * r13
      omega

private lemma local_triple_coatoms (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen30 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) ∈ D)
    (gen29 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (29 : ℕ).testBit a.val)) ∈ D)
    (gen27 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (27 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![2, 2, 2, 1, 1] : Fin 5 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force30 : ∀ i, v i ≤ v (i ||| 30) := indicator_force D d du gen30
  have force29 : ∀ i, v i ≤ v (i ||| 29) := indicator_force D d du gen29
  have force27 : ∀ i, v i ≤ v (i ||| 27) := indicator_force D d du gen27
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 32,
      (∑ j, (![2, 2, 2, 1, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-8, -4, -4, 0, -4, 0, 0, 4, -6, -2, -2, 2, -2, 2, 2, 6,
        -6, -2, -2, 2, -2, 2, 2, 6, -4, 0, 0, 4, 0, 4, 4, 8] : List ℤ).getD i 0 := by
    decide +kernel
  have hm : (List.range 32).map (fun i =>
      (∑ j, (![2, 2, 2, 1, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i =>
        ([-8, -4, -4, 0, -4, 0, 0, 4, -6, -2, -2, 2, -2, 2, 2, 6,
          -6, -2, -2, 2, -2, 2, 2, 6, -4, 0, 0, 4, 0, 4, 4, 8] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_triple_coatoms v bit join force7 force30 force29 force27

private lemma cert_two_triples_sd (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (force7 : ∀ i, v i ≤ v (i ||| 7))
    (force25 : ∀ i, v i ≤ v (i ||| 25))
    (force30 : ∀ i, v i ≤ v (i ||| 30)) :
    (0 : ℤ) ≤ (-16 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  by_contra! hneg
  have bad : (-16 : ℤ) * v 0 + ((-8 : ℤ) * v 1 + ((-10 : ℤ) * v 2 + ((-2 : ℤ) * v 3 + ((-10 : ℤ) * v 4 + ((-2 : ℤ) * v 5 + ((-4 : ℤ) * v 6 + ((4 : ℤ) * v 7 + ((-10 : ℤ) * v 8 + ((-2 : ℤ) * v 9 + ((-4 : ℤ) * v 10 + ((4 : ℤ) * v 11 + ((-4 : ℤ) * v 12 + ((4 : ℤ) * v 13 + ((2 : ℤ) * v 14 + ((10 : ℤ) * v 15 + ((-10 : ℤ) * v 16 + ((-2 : ℤ) * v 17 + ((-4 : ℤ) * v 18 + ((4 : ℤ) * v 19 + ((-4 : ℤ) * v 20 + ((4 : ℤ) * v 21 + ((2 : ℤ) * v 22 + ((10 : ℤ) * v 23 + ((-4 : ℤ) * v 24 + ((4 : ℤ) * v 25 + ((2 : ℤ) * v 26 + ((10 : ℤ) * v 27 + ((2 : ℤ) * v 28 + ((10 : ℤ) * v 29 + ((8 : ℤ) * v 30 + ((16 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))) ≤ (-1 : ℤ) := by omega
  rcases bit 31 with h31 | h31
  · have r0 : -v 11 ≤ 0 := low 11
    have r1 : -v 13 ≤ 0 := low 13
    have r2 : -v 14 ≤ 0 := low 14
    have r3 : -v 19 ≤ 0 := low 19
    have r4 : -v 21 ≤ 0 := low 21
    have r5 : -v 22 ≤ 0 := low 22
    have r6 : -v 26 ≤ 0 := low 26
    have r7 : -v 28 ≤ 0 := low 28
    have r8 : v 31 ≤ 0 := by omega
    have r9 : v 0 ≤ v 7 := force7 0
    have r10 : v 4 ≤ v 7 := force7 4
    have r11 : v 8 ≤ v 15 := force7 8
    have r12 : v 16 ≤ v 23 := force7 16
    have r13 : v 24 ≤ v 31 := force7 24
    have r14 : v 27 ≤ v 31 := force7 27
    have r15 : v 0 ≤ v 25 := force25 0
    have r16 : v 2 ≤ v 27 := force25 2
    have r17 : v 4 ≤ v 29 := force25 4
    have r18 : v 6 ≤ v 31 := force25 6
    have r19 : v 7 ≤ v 31 := force25 7
    have r20 : v 10 ≤ v 27 := force25 10
    have r21 : v 12 ≤ v 29 := force25 12
    have r22 : v 20 ≤ v 29 := force25 20
    have r23 : v 0 ≤ v 30 := force30 0
    have r24 : v 1 ≤ v 31 := force30 1
    have r25 : v 3 ≤ v 31 := force30 3
    have r26 : v 5 ≤ v 31 := force30 5
    have r27 : v 9 ≤ v 31 := force30 9
    have r28 : v 17 ≤ v 31 := force30 17
    have r29 : v 18 ≤ v 30 := force30 18
    have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
      linear_combination 1 * bad + 4 * r0 + 4 * r1 + 2 * r2 + 4 * r3 + 4 * r4 + 2 * r5 + 2 * r6 + 2 * r7 + 24 * r8 + 8 * r9 + 8 * r10 + 10 * r11 + 10 * r12 + 4 * r13 + 4 * r14 + 4 * r15 + 10 * r16 + 2 * r17 + 4 * r18 + 12 * r19 + 4 * r20 + 4 * r21 + 4 * r22 + 4 * r23 + 8 * r24 + 2 * r25 + 2 * r26 + 2 * r27 + 2 * r28 + 4 * r29
    omega
  · rcases bit 1 with hs | hs
    · have r0 : v 1 ≤ 0 := by omega
      have r1 : -v 11 ≤ 0 := low 11
      have r2 : -v 21 ≤ 0 := low 21
      have r3 : -v 31 ≤ -1 := by omega
      have r4 : v 0 ≤ v 7 := force7 0
      have r5 : v 8 ≤ v 15 := force7 8
      have r6 : v 12 ≤ v 15 := force7 12
      have r7 : v 16 ≤ v 23 := force7 16
      have r8 : v 20 ≤ v 23 := force7 20
      have r9 : v 0 ≤ v 25 := force25 0
      have r10 : v 2 ≤ v 27 := force25 2
      have r11 : v 4 ≤ v 29 := force25 4
      have r12 : v 12 ≤ v 29 := force25 12
      have r13 : v 20 ≤ v 29 := force25 20
      have r14 : v 0 ≤ v 30 := force30 0
      have r15 : v 3 + v 16 - v 19 ≤ 1 := join 3 16
      have r16 : v 4 + v 9 - v 13 ≤ 1 := join 4 9
      have r17 : v 4 + v 24 - v 28 ≤ 1 := join 4 24
      have r18 : v 5 + v 8 - v 13 ≤ 1 := join 5 8
      have r19 : v 6 + v 10 - v 14 ≤ 1 := join 6 10
      have r20 : v 6 + v 18 - v 22 ≤ 1 := join 6 18
      have r21 : v 10 + v 24 - v 26 ≤ 1 := join 10 24
      have r22 : v 17 + v 18 - v 19 ≤ 1 := join 17 18
      have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
        linear_combination 1 * bad + 8 * r0 + 4 * r1 + 4 * r2 + 16 * r3 + 4 * r4 + 8 * r5 + 2 * r6 + 8 * r7 + 2 * r8 + 4 * r9 + 10 * r10 + 6 * r11 + 2 * r12 + 2 * r13 + 8 * r14 + 2 * r15 + 2 * r16 + 2 * r17 + 2 * r18 + 2 * r19 + 2 * r20 + 2 * r21 + 2 * r22
      omega
    · have r0 : -v 1 ≤ -1 := by omega
      have r1 : -v 31 ≤ -1 := by omega
      have r2 : v 0 ≤ v 7 := force7 0
      have r3 : v 8 ≤ v 15 := force7 8
      have r4 : v 9 ≤ v 15 := force7 9
      have r5 : v 16 ≤ v 23 := force7 16
      have r6 : v 17 ≤ v 23 := force7 17
      have r7 : v 0 ≤ v 25 := force25 0
      have r8 : v 2 ≤ v 27 := force25 2
      have r9 : v 3 ≤ v 27 := force25 3
      have r10 : v 4 ≤ v 29 := force25 4
      have r11 : v 5 ≤ v 29 := force25 5
      have r12 : v 0 ≤ v 30 := force30 0
      have r13 : v 1 + v 10 - v 11 ≤ 1 := join 1 10
      have r14 : v 1 + v 12 - v 13 ≤ 1 := join 1 12
      have r15 : v 1 + v 18 - v 19 ≤ 1 := join 1 18
      have r16 : v 1 + v 20 - v 21 ≤ 1 := join 1 20
      have r17 : v 2 + v 24 - v 26 ≤ 1 := join 2 24
      have r18 : v 4 + v 24 - v 28 ≤ 1 := join 4 24
      have r19 : v 6 + v 8 - v 14 ≤ 1 := join 6 8
      have r20 : v 6 + v 16 - v 22 ≤ 1 := join 6 16
      have hf : (0 : ℤ) ≤ (-1 : ℤ) := by
        linear_combination 1 * bad + 8 * r0 + 16 * r1 + 4 * r2 + 8 * r3 + 2 * r4 + 8 * r5 + 2 * r6 + 4 * r7 + 8 * r8 + 2 * r9 + 8 * r10 + 2 * r11 + 8 * r12 + 4 * r13 + 4 * r14 + 4 * r15 + 4 * r16 + 2 * r17 + 2 * r18 + 2 * r19 + 2 * r20
      omega

private lemma local_two_triples_sd (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen7 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) ∈ D)
    (gen25 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val)) ∈ D)
    (gen30 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![4, 3, 3, 3, 3] : Fin 5 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
  let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
  have du := decode_union 5
  have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
  have join := indicator_join D closed d du
  have force7 : ∀ i, v i ≤ v (i ||| 7) := indicator_force D d du gen7
  have force25 : ∀ i, v i ≤ v (i ||| 25) := indicator_force D d du gen25
  have force30 : ∀ i, v i ≤ v (i ||| 30) := indicator_force D d du gen30
  have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
  have nd : ((List.range 32).map d).Nodup := by decide +kernel
  rw [indexed_sum D _ d _ all nd]
  have hs : ∀ i ∈ List.range 32,
      (∑ j, (![4, 3, 3, 3, 3] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
      ([-16, -8, -10, -2, -10, -2, -4, 4, -10, -2, -4, 4, -4, 4, 2, 10,
        -10, -2, -4, 4, -4, 4, 2, 10, -4, 4, 2, 10, 2, 10, 8, 16] : List ℤ).getD i 0 := by
    decide +kernel
  have hm : (List.range 32).map (fun i =>
      (∑ j, (![4, 3, 3, 3, 3] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
        (if d i ∈ D then (1 : ℤ) else 0)) =
      (List.range 32).map (fun i =>
        ([-16, -8, -10, -2, -10, -2, -4, 4, -10, -2, -4, 4, -4, 4, 2, 10,
          -10, -2, -4, 4, -4, 4, 2, 10, -4, 4, 2, 10, 2, 10, 8, 16] : List ℤ).getD i 0 * v i) := by
    apply List.map_congr_left
    intro i hi
    rw [hs i hi]
  rw [hm]
  exact cert_two_triples_sd v bit join force7 force25 force30

lemma prove_h2 : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1.H2 := by
  classical
  intro n F huc hcases
  rcases hcases with ⟨U, hU5, hall⟩ | ⟨S, hSF, U, hS3, hSU, hU5, hall⟩ |
    ⟨A, hAF, B, hBF, hA3, hB3, hAB1, hsdF⟩
  · obtain ⟨e, he⟩ := coordinates U hU5
    have hmem (j : Fin 5) : ((univ : Finset (Fin 5)).erase j).map e ∈ F := by
      rw [map_erase, he]
      apply hall
      rw [← he]
      exact mem_map_of_mem e (mem_univ j)
    apply local_criterion F e (![1, 1, 1, 1, 1] : Fin 5 → ℤ)
      (by decide +kernel) (by decide +kernel) huc
    intro D closed gens
    apply local_fc45 D closed
    · apply gens
      have hd : (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) = univ.erase 0 := by
        decide +kernel
      rw [hd]; exact hmem 0
    · apply gens
      have hd : (univ.filter (fun a : Fin 5 => (29 : ℕ).testBit a.val)) = univ.erase 1 := by
        decide +kernel
      rw [hd]; exact hmem 1
    · apply gens
      have hd : (univ.filter (fun a : Fin 5 => (27 : ℕ).testBit a.val)) = univ.erase 2 := by
        decide +kernel
      rw [hd]; exact hmem 2
    · apply gens
      have hd : (univ.filter (fun a : Fin 5 => (23 : ℕ).testBit a.val)) = univ.erase 3 := by
        decide +kernel
      rw [hd]; exact hmem 3
    · apply gens
      have hd : (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) = univ.erase 4 := by
        decide +kernel
      rw [hd]; exact hmem 4
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS3
    have hS3' : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
    have hUS2 : (U \ {a, b, c}).card = 2 := by
      rw [card_sdiff_of_subset hSU, hU5, hS3']
    obtain ⟨d, x, hdx, hUS⟩ := card_eq_two.mp hUS2
    have hd : d ∈ U \ {a, b, c} := by rw [hUS]; simp
    have hx : x ∈ U \ {a, b, c} := by rw [hUS]; simp
    have hd_not : d ∉ ({a, b, c} : Finset (Fin n)) := (mem_sdiff.mp hd).2
    have hx_not : x ∉ ({a, b, c} : Finset (Fin n)) := (mem_sdiff.mp hx).2
    have had : a ≠ d := fun h => hd_not (by simp [h])
    have hbd : b ≠ d := fun h => hd_not (by simp [h])
    have hcd : c ≠ d := fun h => hd_not (by simp [h])
    have hax : a ≠ x := fun h => hx_not (by simp [h])
    have hbx : b ≠ x := fun h => hx_not (by simp [h])
    have hcx : c ≠ x := fun h => hx_not (by simp [h])
    have hn : [a, b, c, d, x].Nodup := by
      simp [hab, hac, had, hax, hbc, hbd, hbx, hcd, hcx, hdx]
    let e : Fin 5 ↪ Fin n := ⟨[a, b, c, d, x].get, List.nodup_iff_injective_get.mp hn⟩
    have heU : (univ : Finset (Fin 5)).map e = U := by
      have hu5 : (univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide +kernel
      have hUeq : U = {a, b, c} ∪ (U \ {a, b, c}) := (union_sdiff_of_subset hSU).symm
      rw [hu5, hUeq, hUS]
      ext y
      simp only [mem_map, mem_insert, mem_singleton, mem_union, e, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp
      · rintro ((rfl | rfl | rfl) | (rfl | rfl))
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨1, by simp, rfl⟩
        · exact ⟨2, by simp, rfl⟩
        · exact ⟨3, by simp, rfl⟩
        · exact ⟨4, by simp, rfl⟩
    apply local_criterion F e (![2, 2, 2, 1, 1] : Fin 5 → ℤ)
      (by decide +kernel) (by decide +kernel) huc
    intro D closed gens
    apply local_triple_coatoms D closed
    · apply gens
      have hd7 : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by
        decide +kernel
      rw [hd7, map_insert, map_insert, map_singleton]
      exact hSF
    · apply gens
      have hd30 : (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) = univ.erase 0 := by
        decide +kernel
      rw [hd30, map_erase, heU]
      exact hall a (by simp)
    · apply gens
      have hd29 : (univ.filter (fun a : Fin 5 => (29 : ℕ).testBit a.val)) = univ.erase 1 := by
        decide +kernel
      rw [hd29, map_erase, heU]
      exact hall b (by simp)
    · apply gens
      have hd27 : (univ.filter (fun a : Fin 5 => (27 : ℕ).testBit a.val)) = univ.erase 2 := by
        decide +kernel
      rw [hd27, map_erase, heU]
      exact hall c (by simp)
  · obtain ⟨a, hAB_eq⟩ := card_eq_one.mp hAB1
    have haAB : a ∈ A ∩ B := by rw [hAB_eq]; simp
    obtain ⟨haA, haB⟩ := mem_inter.mp haAB
    have hAsB2 : (A \ B).card = 2 := by
      have := card_sdiff_add_card_inter A B
      omega
    have hBsA2 : (B \ A).card = 2 := by
      have := card_sdiff_add_card_inter B A
      rw [inter_comm] at this
      omega
    obtain ⟨b, c, hbc, hAsB⟩ := card_eq_two.mp hAsB2
    obtain ⟨d, x, hdx, hBsA⟩ := card_eq_two.mp hBsA2
    have hb : b ∈ A \ B := by rw [hAsB]; simp
    have hc : c ∈ A \ B := by rw [hAsB]; simp
    have hd : d ∈ B \ A := by rw [hBsA]; simp
    have hx : x ∈ B \ A := by rw [hBsA]; simp
    obtain ⟨hbA, hbB⟩ := mem_sdiff.mp hb
    obtain ⟨hcA, hcB⟩ := mem_sdiff.mp hc
    obtain ⟨hdB, hdA⟩ := mem_sdiff.mp hd
    obtain ⟨hxB, hxA⟩ := mem_sdiff.mp hx
    have hab : a ≠ b := fun h => hbB (h ▸ haB)
    have hac : a ≠ c := fun h => hcB (h ▸ haB)
    have had : a ≠ d := fun h => hdA (h ▸ haA)
    have hax : a ≠ x := fun h => hxA (h ▸ haA)
    have hbd : b ≠ d := fun h => hdA (h ▸ hbA)
    have hbx : b ≠ x := fun h => hxA (h ▸ hbA)
    have hcd : c ≠ d := fun h => hdA (h ▸ hcA)
    have hcx : c ≠ x := fun h => hxA (h ▸ hcA)
    have hn : [a, b, c, d, x].Nodup := by
      simp [hab, hac, had, hax, hbc, hbd, hbx, hcd, hcx, hdx]
    let e : Fin 5 ↪ Fin n := ⟨[a, b, c, d, x].get, List.nodup_iff_injective_get.mp hn⟩
    have hAeq : ({a, b, c} : Finset (Fin n)) = A := by
      rw [← sdiff_union_inter A B, hAsB, hAB_eq]
      ext y; simp; tauto
    have hBeq : ({a, d, x} : Finset (Fin n)) = B := by
      rw [← sdiff_union_inter B A, inter_comm, hBsA, hAB_eq]
      ext y; simp; tauto
    have hSDeq : ({b, c, d, x} : Finset (Fin n)) = (A \ B) ∪ (B \ A) := by
      rw [hAsB, hBsA]
      ext y; simp; tauto
    apply local_criterion F e (![4, 3, 3, 3, 3] : Fin 5 → ℤ)
      (by decide +kernel) (by decide +kernel) huc
    intro D closed gens
    apply local_two_triples_sd D closed
    · apply gens
      have hd7 : (univ.filter (fun a : Fin 5 => (7 : ℕ).testBit a.val)) = {0, 1, 2} := by
        decide +kernel
      rw [hd7, map_insert, map_insert, map_singleton]
      exact hAeq.symm ▸ hAF
    · apply gens
      have hd25 : (univ.filter (fun a : Fin 5 => (25 : ℕ).testBit a.val)) = {0, 3, 4} := by
        decide +kernel
      rw [hd25, map_insert, map_insert, map_singleton]
      exact hBeq.symm ▸ hBF
    · apply gens
      have hd30 : (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) = {1, 2, 3, 4} := by
        decide +kernel
      rw [hd30, map_insert, map_insert, map_insert, map_singleton]
      exact hSDeq.symm ▸ hsdF

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H2.prove_h2
