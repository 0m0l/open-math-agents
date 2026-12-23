import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step H2 of reductions/ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean (reduction PR #302467 by @NotoriousPyro).

/-! Proof of `H2` (own argument, proverW46): for a cubic instance (each triple has three distinct
entries below `n = cs.length`, each `j < n` lies in exactly three triples), double counting gives
`∑ₜ #(row t ∩ S) = 3 #S` for every `S ⊆ range n`.
* A positive 1-in-3 assignment `f` gives `S = {j < n | f j}` with every `#(row t ∩ S) = 1`,
  so `n = 3 #S`.
* A packing `S` has `n ≤ 3 #S = ∑ₜ #(row t ∩ S)` with `n` terms each `≤ 1`, so every term is `1`
  and `f j = decide (j ∈ S)` is a 1-in-3 assignment. -/

namespace OMA.W46Pack

open Finset

/-- The reduction's `row`, verbatim. -/
def row (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}

theorem distinct3 (t : ℕ × ℕ × ℕ) (h3 : (row t).card = 3) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  unfold row at h3
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rw [h] at h3
    have := Finset.card_le_two (a := t.2.1) (b := t.2.2)
    simp at h3
    omega
  · rw [h] at h3
    have := Finset.card_le_two (a := t.2.2) (b := t.2.1)
    rw [Finset.pair_comm] at h3
    simp at h3
    omega
  · rw [h] at h3
    have := Finset.card_le_two (a := t.1) (b := t.2.2)
    simp at h3
    omega

theorem cnt (t : ℕ × ℕ × ℕ) (h3 : (row t).card = 3) (S : Finset ℕ) :
    (row t ∩ S).card = (if t.1 ∈ S then 1 else 0) + (if t.2.1 ∈ S then 1 else 0) +
      (if t.2.2 ∈ S then 1 else 0) := by
  obtain ⟨h1, h2, h3'⟩ := distinct3 t h3
  unfold row
  by_cases ha : t.1 ∈ S <;> by_cases hb : t.2.1 ∈ S <;> by_cases hc : t.2.2 ∈ S <;>
    simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, ha, hb, hc,
      Finset.card_insert_of_notMem, h1, h2, h3']

theorem one3_iff (x y z : Bool) :
    ((x && !y && !z) || (!x && y && !z) || (!x && !y && z)) = true ↔
      (if x = true then 1 else 0) + (if y = true then 1 else 0) + (if z = true then 1 else 0) = 1 := by
  cases x <;> cases y <;> cases z <;> simp

theorem swap {α : Type} (l : List α) (S : Finset ℕ) (h : ℕ → α → ℕ) :
    (l.map fun t => ∑ j ∈ S, h j t).sum = ∑ j ∈ S, (l.map (h j)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_cons, Finset.sum_add_distrib, ih]

theorem count_eq (l : List (ℕ × ℕ × ℕ)) (j : ℕ) :
    (l.map fun t => if j ∈ row t then 1 else 0).sum =
      (l.filter fun t => decide (j ∈ row t)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : j ∈ row a
    · simp [h, ih]
      omega
    · simp [h, ih]

theorem double (cs : List (ℕ × ℕ × ℕ))
    (hc : ∀ j < cs.length, (cs.filter fun t => decide (j ∈ row t)).length = 3)
    (S : Finset ℕ) (hS : S ⊆ Finset.range cs.length) :
    (cs.map fun t => (row t ∩ S).card).sum = 3 * S.card := by
  have e1 : ∀ t, (row t ∩ S).card = ∑ j ∈ S, if j ∈ row t then 1 else 0 := by
    intro t
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp [and_comm]
  simp only [e1]
  rw [swap]
  rw [Finset.sum_congr rfl (fun j hj => by
    rw [count_eq, hc j (Finset.mem_range.1 (hS hj))])]
  simp [mul_comm]

theorem sum_le (l : List (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℕ) (h : ∀ t ∈ l, c t ≤ 1) :
    (l.map c).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih (fun t ht => h t (by simp [ht]))
    omega

theorem sum_lt (l : List (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℕ) (h : ∀ t ∈ l, c t ≤ 1)
    (t0 : ℕ × ℕ × ℕ) (ht0 : t0 ∈ l) (h0 : c t0 = 0) : (l.map c).sum < l.length := by
  induction l with
  | nil => simp at ht0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases List.mem_cons.1 ht0 with rfl | hl
    · have := sum_le l c (fun t ht => h t (by simp [ht]))
      omega
    · have := h a (by simp)
      have := ih (fun t ht => h t (by simp [ht])) hl
      omega

theorem main (cs : List (ℕ × ℕ × ℕ))
    (hcub : (∀ t ∈ cs, (row t).card = 3 ∧ row t ⊆ Finset.range cs.length) ∧
      ∀ j < cs.length, (cs.filter fun t => decide (j ∈ row t)).length = 3) :
    (∃ f : ℕ → Bool, ∀ t ∈ cs,
        ((f t.1 && !f t.2.1 && !f t.2.2) ||
         (!f t.1 && f t.2.1 && !f t.2.2) ||
         (!f t.1 && !f t.2.1 && f t.2.2)) = true) ↔
      ∃ S : Finset ℕ, S ⊆ Finset.range cs.length ∧ cs.length ≤ 3 * S.card ∧
        ∀ t ∈ cs, (row t ∩ S).card ≤ 1 := by
  constructor
  · rintro ⟨f, hf⟩
    let S := (Finset.range cs.length).filter fun j => f j = true
    have hS : S ⊆ Finset.range cs.length := Finset.filter_subset _ _
    have hone : ∀ t ∈ cs, (row t ∩ S).card = 1 := by
      intro t ht
      obtain ⟨h3, hsub⟩ := hcub.1 t ht
      have hmem : ∀ j ∈ row t, (j ∈ S ↔ f j = true) := by
        intro j hj
        simp [S, Finset.mem_range.1 (hsub hj)]
      rw [cnt t h3 S, if_congr (hmem _ (by simp [row])) rfl rfl,
        if_congr (hmem _ (by simp [row])) rfl rfl, if_congr (hmem _ (by simp [row])) rfl rfl]
      exact (one3_iff _ _ _).1 (hf t ht)
    refine ⟨S, hS, ?_, fun t ht => (hone t ht).le⟩
    have hd := double cs hcub.2 S hS
    have : (cs.map fun t => (row t ∩ S).card).sum = cs.length := by
      rw [List.map_congr_left hone]
      simp
    omega
  · rintro ⟨S, hS, hn, hle⟩
    refine ⟨fun j => decide (j ∈ S), fun t ht => ?_⟩
    have hd := double cs hcub.2 S hS
    have hone : (row t ∩ S).card = 1 := by
      have h1 := hle t ht
      by_contra hne
      have h0 : (row t ∩ S).card = 0 := by omega
      have := sum_lt cs (fun t => (row t ∩ S).card) hle t ht h0
      omega
    rw [cnt t (hcub.1 t ht).1 S] at hone
    rw [one3_iff]
    simpa using hone

end OMA.W46Pack

theorem OMA.solution :
    OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun cs hcub => OMA.W46Pack.main cs hcub
