import OMAReductions.R_oeis_a274274_R1
import Mathlib

namespace OMAFaddatA274274

open OMA.S_oeis_a274274

def aB (n : ℕ) : Bool :=
  (List.range 7).any (fun x => (List.range 15).any (fun y => (List.range 15).any
    (fun z => (x ^ 3 + y ^ 2 + z ^ 2 == n) && decide (y ≤ z))))

def repB (c n : ℕ) : Bool :=
  (List.range 7).any (fun x => (List.range 15).any (fun y => (List.range 15).any
    (fun z => x ^ 3 + y ^ 2 + c * z ^ 2 == n)))

theorem aB_sound (n : ℕ) (h : aB n = true) : 0 < a n := by
  simp only [aB, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨x, _, y, _, z, _, he, hyz⟩ := h
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, z), ?_⟩
  have h1 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
  have h2 : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
  have h3 : z ≤ z ^ 2 := Nat.le_self_pow (by norm_num) z
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, ?_, ?_⟩, he, hyz⟩ <;> omega

theorem repB_sound (c n : ℕ) (h : repB c n = true) : rep c n := by
  simp only [repB, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨x, _, y, _, z, _, he⟩ := h
  exact ⟨x, y, z, he⟩

def noA : List ℕ := [7, 15, 22, 23, 39, 55, 70, 71, 78, 87, 94, 103, 111, 115, 119, 120, 139, 167]

def rowB (n : ℕ) : Bool :=
  (aB n || decide (n % 4 = 3 ∨ n % 8 = 6 ∨ n % 32 = 24)) &&
  (aB n || (decide (2 ≤ n) && aB (n - 2))) &&
  (aB n || (decide (6 ≤ n) && aB (n - 6))) &&
  (repB 3 n || (decide (3 ≤ n) && repB 3 (n - 3))) &&
  ([4, 5, 11, 12] : List ℕ).all (fun d => repB 2 n || (decide (d ≤ n) && repB 2 (n - d)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table : (List.range 201).all rowB = true := by decide +kernel

theorem not_form (n : ℕ) (hn : n % 4 = 3 ∨ n % 8 = 6 ∨ n % 32 = 24) (k m : ℕ)
    (h : n = 2 ^ k * (4 * m + 1)) : False := by
  match k with
  | 0 => simp at h; omega
  | 1 => simp at h; omega
  | 2 => norm_num at h; omega
  | 3 => norm_num at h; omega
  | j + 4 =>
    have e : n = 16 * (2 ^ j * (4 * m + 1)) := by rw [h]; ring
    generalize 2 ^ j * (4 * m + 1) = t at e
    omega

end OMAFaddatA274274

open OMAFaddatA274274 in
theorem OMA.solution : OMA.R_oeis_a274274_R1.H1 := by
  intro n hn
  have h := List.all_eq_true.mp table n (List.mem_range.mpr (by omega))
  simp only [rowB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases h1 with h1 | ⟨h1, h1'⟩
    · exact Or.inl (aB_sound n h1)
    · exact Or.inr ⟨h1, aB_sound _ h1'⟩
  · rcases h2 with h2 | ⟨h2, h2'⟩
    · exact Or.inl (aB_sound n h2)
    · exact Or.inr ⟨h2, aB_sound _ h2'⟩
  · intro k m hkm _ _ _ _
    rcases h0 with h0 | h0
    · exact aB_sound n h0
    · exact (not_form n h0 k m hkm).elim
  · rcases h3 with h3 | ⟨h3, h3'⟩
    · exact Or.inl (repB_sound 3 n h3)
    · exact Or.inr ⟨h3, repB_sound 3 _ h3'⟩
  · intro d hd
    have hd' : d ∈ ([4, 5, 11, 12] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hd
    rcases h4 d hd' with h | ⟨h, h'⟩
    · exact Or.inl (repB_sound 2 n h)
    · exact Or.inr ⟨h, repB_sound 2 _ h'⟩
