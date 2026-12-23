import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Five-point four-uniform completeness FC(4, 5) = 5
(mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1).

If a five-element set U has all five of its four-element subsets U.erase i in a union-closed
family F, uniform unit weights supported on U have nonnegative excess on every outside-trace fiber,
certified by two integer Farkas linear combinations splitting on whether the empty trace lies in D.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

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

private lemma cert_fc45_z1 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_force23 : ∀ i, v i ≤ v (i ||| 23))
    (_force27 : ∀ i, v i ≤ v (i ||| 27))
    (_force29 : ∀ i, v i ≤ v (i ||| 29))
    (_force30 : ∀ i, v i ≤ v (i ||| 30))
    (_fixed : ∀ i ∈ ([0,31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (5 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : -v 0 ≤ -1 := neg_le_neg (_fixed 0 (by decide +kernel)).ge
  have hrow2 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow3 : v 0 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 0)
  have hrow4 : v 0 - v 23 ≤ 0 := sub_nonpos.mpr (_force23 0)
  have hrow5 : v 0 - v 27 ≤ 0 := sub_nonpos.mpr (_force27 0)
  have hrow6 : v 0 - v 29 ≤ 0 := sub_nonpos.mpr (_force29 0)
  have hrow7 : v 0 - v 30 ≤ 0 := sub_nonpos.mpr (_force30 0)
  have hrow8 : v 1 + v 2 - v 3 ≤ 1 := _join 1 2
  have hrow9 : v 1 + v 12 - v 13 ≤ 1 := _join 1 12
  have hrow10 : v 1 + v 20 - v 21 ≤ 1 := _join 1 20
  have hrow11 : v 2 + v 4 - v 6 ≤ 1 := _join 2 4
  have hrow12 : v 3 + v 10 - v 11 ≤ 1 := _join 3 10
  have hrow13 : v 3 + v 16 - v 19 ≤ 1 := _join 3 16
  have hrow14 : v 4 + v 8 - v 12 ≤ 1 := _join 4 8
  have hrow15 : v 5 + v 6 - v 7 ≤ 1 := _join 5 6
  have hrow16 : v 6 + v 8 - v 14 ≤ 1 := _join 6 8
  have hrow17 : v 6 + v 16 - v 22 ≤ 1 := _join 6 16
  have hrow18 : v 8 + v 18 - v 26 ≤ 1 := _join 8 18
  have hrow19 : v 9 + v 16 - v 25 ≤ 1 := _join 9 16
  have hrow20 : v 12 + v 24 - v 28 ≤ 1 := _join 12 24
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (5 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 10 * hrow0 + (high 17) + 5 * hrow2 + 3 * hrow3 + 3 * hrow4 + 3 * hrow5 + 3 * hrow6 + 3 * hrow7 + hrow8 + hrow9 + hrow10 + 2 * hrow11 + hrow12 + hrow13 + hrow14 + hrow15 + hrow16 + hrow17 + hrow18 + hrow19 + hrow20
  omega

private lemma cert_fc45_z0 (v : ℕ → ℤ) (bit : ∀ i, v i = 0 ∨ v i = 1)
    (_join : ∀ i j, v i + v j - v (i ||| j) ≤ 1)
    (_force15 : ∀ i, v i ≤ v (i ||| 15))
    (_force23 : ∀ i, v i ≤ v (i ||| 23))
    (_force27 : ∀ i, v i ≤ v (i ||| 27))
    (_force29 : ∀ i, v i ≤ v (i ||| 29))
    (_force30 : ∀ i, v i ≤ v (i ||| 30))
    (_small : ∀ i ∈ ([0] : List ℕ), v i = 0)
    (_fixed : ∀ i ∈ ([31] : List ℕ), v i = 1) :
    (0 : ℤ) ≤ (-5 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (5 : ℤ) * v 31 := by
  have low (i : ℕ) : -v i ≤ 0 := by rcases bit i with h | h <;> omega
  have high (i : ℕ) : v i ≤ 1 := by rcases bit i with h | h <;> omega
  have hrow0 : v 0 ≤ 0 := (_small 0 (by decide +kernel)).le
  have hrow6 : -v 31 ≤ -1 := neg_le_neg (_fixed 31 (by decide +kernel)).ge
  have hrow7 : v 2 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 2)
  have hrow8 : v 5 - v 15 ≤ 0 := sub_nonpos.mpr (_force15 5)
  have hrow9 : v 16 - v 23 ≤ 0 := sub_nonpos.mpr (_force23 16)
  have hrow10 : v 1 - v 27 ≤ 0 := sub_nonpos.mpr (_force27 1)
  have hrow11 : v 8 - v 29 ≤ 0 := sub_nonpos.mpr (_force29 8)
  have hrow12 : v 24 - v 29 ≤ 0 := sub_nonpos.mpr (_force29 24)
  have hrow13 : v 4 - v 30 ≤ 0 := sub_nonpos.mpr (_force30 4)
  have hrow14 : v 10 - v 30 ≤ 0 := sub_nonpos.mpr (_force30 10)
  have hrow15 : v 2 + v 12 - v 14 ≤ 1 := _join 2 12
  have hrow16 : v 3 + v 6 - v 7 ≤ 1 := _join 3 6
  have hrow17 : v 4 + v 18 - v 22 ≤ 1 := _join 4 18
  have hrow18 : v 8 + v 20 - v 28 ≤ 1 := _join 8 20
  have hrow19 : v 9 + v 17 - v 25 ≤ 1 := _join 9 17
  by_contra! hfail
  have bad : (-5 : ℤ) * v 0 + (-3 : ℤ) * v 1 + (-3 : ℤ) * v 2 + (-1 : ℤ) * v 3 + (-3 : ℤ) * v 4 + (-1 : ℤ) * v 5 + (-1 : ℤ) * v 6 + (1 : ℤ) * v 7 + (-3 : ℤ) * v 8 + (-1 : ℤ) * v 9 + (-1 : ℤ) * v 10 + (1 : ℤ) * v 11 + (-1 : ℤ) * v 12 + (1 : ℤ) * v 13 + (1 : ℤ) * v 14 + (3 : ℤ) * v 15 + (-3 : ℤ) * v 16 + (-1 : ℤ) * v 17 + (-1 : ℤ) * v 18 + (1 : ℤ) * v 19 + (-1 : ℤ) * v 20 + (1 : ℤ) * v 21 + (1 : ℤ) * v 22 + (3 : ℤ) * v 23 + (-1 : ℤ) * v 24 + (1 : ℤ) * v 25 + (1 : ℤ) * v 26 + (3 : ℤ) * v 27 + (1 : ℤ) * v 28 + (3 : ℤ) * v 29 + (3 : ℤ) * v 30 + (5 : ℤ) * v 31 ≤ (-1 : ℤ) := by omega
  have hfalse : (0 : ℤ) ≤ (-1 : ℤ) := by
    linear_combination bad + 5 * hrow0 + (low 11) + (low 13) + (low 19) + (low 21) + (low 26) + 5 * hrow6 + 2 * hrow7 + hrow8 + 3 * hrow9 + 3 * hrow10 + 2 * hrow11 + hrow12 + 2 * hrow13 + hrow14 + hrow15 + hrow16 + hrow17 + hrow18 + hrow19
  omega

private lemma local_fc45 (D : Finset (Finset (Fin 5)))
    (closed : ∀ X ∈ D, ∀ Y ∈ D, X ∪ Y ∈ D)
    (gen15 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) ∈ D)
    (gen23 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (23 : ℕ).testBit a.val)) ∈ D)
    (gen27 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (27 : ℕ).testBit a.val)) ∈ D)
    (gen29 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (29 : ℕ).testBit a.val)) ∈ D)
    (gen30 : ∀ U ∈ D, U ∪ (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) ∈ D) :
    0 ≤ ∑ U ∈ D, ∑ i, (![1, 1, 1, 1, 1] : Fin 5 → ℤ) i * (if i ∈ U then (1 : ℤ) else -1) := by
  classical
  by_cases hne : D.Nonempty
  · let d (i : ℕ) : Finset (Fin 5) := univ.filter (fun a => i.testBit a.val)
    let v (i : ℕ) : ℤ := if d i ∈ D then 1 else 0
    have du := decode_union 5
    have bit (i) : v i = 0 ∨ v i = 1 := by dsimp [v]; split <;> simp
    have join := indicator_join D closed d du
    have force15 : ∀ i, v i ≤ v (i ||| 15) := indicator_force D d du gen15
    have force23 : ∀ i, v i ≤ v (i ||| 23) := indicator_force D d du gen23
    have force27 : ∀ i, v i ≤ v (i ||| 27) := indicator_force D d du gen27
    have force29 : ∀ i, v i ≤ v (i ||| 29) := indicator_force D d du gen29
    have force30 : ∀ i, v i ≤ v (i ||| 30) := indicator_force D d du gen30
    obtain ⟨X₀, hX₀⟩ := hne
    have htop_mem : d 31 ∈ D := by
      have h1 : X₀ ∪ d 15 ∈ D := gen15 X₀ hX₀
      have h2 : (X₀ ∪ d 15) ∪ d 30 ∈ D := gen30 _ h1
      have hu : d 15 ∪ d 30 = univ := by decide +kernel
      have hd31 : d 31 = univ := by decide +kernel
      have he : (X₀ ∪ d 15) ∪ d 30 = d 31 := by
        rw [union_assoc, hu, hd31]
        ext a
        simp only [mem_union, mem_univ, or_true]
      exact he ▸ h2
    have hv31 : v 31 = 1 := by simp [v, htop_mem]
    have all : ((List.range 32).map d).toFinset = univ := by decide +kernel
    have nd : ((List.range 32).map d).Nodup := by decide +kernel
    rw [indexed_sum D _ d _ all nd]
    have hs : ∀ i ∈ List.range 32,
        (∑ j, (![1, 1, 1, 1, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) =
        ([-5, -3, -3, -1, -3, -1, -1, 1, -3, -1, -1, 1, -1, 1, 1, 3, -3, -1, -1, 1, -1, 1, 1, 3, -1, 1, 1, 3, 1, 3, 3, 5] : List ℤ).getD i 0 := by decide +kernel
    have hm : (List.range 32).map (fun i =>
        (∑ j, (![1, 1, 1, 1, 1] : Fin 5 → ℤ) j * (if j ∈ d i then (1 : ℤ) else -1)) *
          (if d i ∈ D then (1 : ℤ) else 0)) =
        (List.range 32).map (fun i =>
          ([-5, -3, -3, -1, -3, -1, -1, 1, -3, -1, -1, 1, -1, 1, 1, 3, -3, -1, -1, 1, -1, 1, 1, 3, -1, 1, 1, 3, 1, 3, 3, 5] : List ℤ).getD i 0 * v i) := by
      apply List.map_congr_left
      intro i hi
      rw [hs i hi]
    rw [hm]
    change (0 : ℤ) ≤ ((-5 : ℤ) * v 0 + ((-3 : ℤ) * v 1 + ((-3 : ℤ) * v 2 + ((-1 : ℤ) * v 3 + ((-3 : ℤ) * v 4 + ((-1 : ℤ) * v 5 + ((-1 : ℤ) * v 6 + ((1 : ℤ) * v 7 + ((-3 : ℤ) * v 8 + ((-1 : ℤ) * v 9 + ((-1 : ℤ) * v 10 + ((1 : ℤ) * v 11 + ((-1 : ℤ) * v 12 + ((1 : ℤ) * v 13 + ((1 : ℤ) * v 14 + ((3 : ℤ) * v 15 + ((-3 : ℤ) * v 16 + ((-1 : ℤ) * v 17 + ((-1 : ℤ) * v 18 + ((1 : ℤ) * v 19 + ((-1 : ℤ) * v 20 + ((1 : ℤ) * v 21 + ((1 : ℤ) * v 22 + ((3 : ℤ) * v 23 + ((-1 : ℤ) * v 24 + ((1 : ℤ) * v 25 + ((1 : ℤ) * v 26 + ((3 : ℤ) * v 27 + ((1 : ℤ) * v 28 + ((3 : ℤ) * v 29 + ((3 : ℤ) * v 30 + ((5 : ℤ) * v 31 + 0))))))))))))))))))))))))))))))))
    by_cases h0 : d 0 ∈ D
    · have hv0 : v 0 = 1 := by simp [v, h0]
      have hmem01 : ∀ i ∈ ([0,31] : List ℕ), i = 0 ∨ i = 31 := by decide +kernel
      have hfx : ∀ i ∈ ([0,31] : List ℕ), v i = 1 := by
        intro i hi
        rcases hmem01 i hi with rfl | rfl
        · exact hv0
        · exact hv31
      have cert := cert_fc45_z1 v bit join force15 force23 force27 force29 force30 hfx
      linarith only [cert]
    · have hv0 : v 0 = 0 := by simp [v, h0]
      have hmem0 : ∀ i ∈ ([0] : List ℕ), i = 0 := by decide +kernel
      have hsm : ∀ i ∈ ([0] : List ℕ), v i = 0 := by
        intro i hi
        rw [hmem0 i hi]
        exact hv0
      have hmem31 : ∀ i ∈ ([31] : List ℕ), i = 31 := by decide +kernel
      have hfx : ∀ i ∈ ([31] : List ℕ), v i = 1 := by
        intro i hi
        rw [hmem31 i hi]
        exact hv31
      have cert := cert_fc45_z0 v bit join force15 force23 force27 force29 force30 hsm hfx
      linarith only [cert]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma map_erase_univ {m : ℕ} (e : Fin 5 ↪ Fin m) (j : Fin 5) :
    ((univ : Finset (Fin 5)).erase j).map e = (univ.map e).erase (e j) := by
  ext x
  simp only [mem_map, mem_erase, mem_univ, true_and, and_true]
  constructor
  · rintro ⟨a, haj, rfl⟩
    exact ⟨fun h => haj (e.injective h), a, rfl⟩
  · rintro ⟨hne, a, rfl⟩
    exact ⟨a, fun h => hne (congrArg e h), rfl⟩

lemma prove_h1 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  classical
  intro m F U huc hU5 hcoat
  obtain ⟨e, heU⟩ := coordinates U hU5
  apply local_criterion F e (![1, 1, 1, 1, 1] : Fin 5 → ℤ)
    (by decide +kernel) (by decide +kernel) huc
  intro D closed gens
  have hmem (j : Fin 5) : ((univ : Finset (Fin 5)).erase j).map e ∈ F := by
    rw [map_erase_univ e j, heU]
    apply hcoat (e j)
    rw [← heU]
    exact mem_map_of_mem e (mem_univ j)
  apply local_fc45 D closed
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (15 : ℕ).testBit a.val)) =
        univ.erase ⟨4, by decide⟩ := by decide +kernel
    rw [hd]
    exact hmem ⟨4, by decide⟩
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (23 : ℕ).testBit a.val)) =
        univ.erase ⟨3, by decide⟩ := by decide +kernel
    rw [hd]
    exact hmem ⟨3, by decide⟩
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (27 : ℕ).testBit a.val)) =
        univ.erase ⟨2, by decide⟩ := by decide +kernel
    rw [hd]
    exact hmem ⟨2, by decide⟩
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (29 : ℕ).testBit a.val)) =
        univ.erase ⟨1, by decide⟩ := by decide +kernel
    rw [hd]
    exact hmem ⟨1, by decide⟩
  · apply gens
    have hd : (univ.filter (fun a : Fin 5 => (30 : ℕ).testBit a.val)) =
        univ.erase ⟨0, by decide⟩ := by decide +kernel
    rw [hd]
    exact hmem ⟨0, by decide⟩

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1.prove_h1
