import OMAStatements.S_mo_140916
import Mathlib

open OMA.S_mo_140916 in
theorem OMA.solution : type_of% @OMA.S_mo_140916.main := by
  have hle : ∀ (f : Fin 4 → ℝ) k, f k ≤ max4 f := by
    intro f k; fin_cases k <;> simp [max4]
  have hex : ∀ f : Fin 4 → ℝ, ∃ i, f i = max4 f := by
    intro f
    simp only [max4]
    rcases max_choice (f 0) (f 1) with h1 | h1 <;> rcases max_choice (f 2) (f 3) with h2 | h2 <;>
      rw [h1, h2] <;> rcases max_choice (max (f 0) (f 1)) (max (f 2) (f 3)) with h3 | h3 <;>
      rw [h1, h2] at h3 <;> rw [h3]
    all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have hmax : ∀ (f : Fin 4 → ℝ) i, (∀ k, f k ≤ f i) ↔ f i = max4 f := by
    intro f i
    constructor
    · intro h
      apply le_antisymm (hle f i)
      simp only [max4]
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
    · intro h k; rw [h]; exact hle f k
  have p1 : ∀ (one : Bool) (x p : Point), dist one x p = max4 (forms one x p) := by
    intro one x p
    cases one
    · simp [OMA.S_mo_140916.dist, forms, max4, abs_eq_max_neg]
    · simp only [OMA.S_mo_140916.dist, forms, max4, if_true]
      simp
      rcases le_total 0 (x.1 - p.1) with ha | ha <;> rcases le_total 0 (x.2 - p.2) with hb | hb <;>
        simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;>
        apply le_antisymm <;>
        simp only [le_max_iff, max_le_iff] <;> first | (refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) |
          (first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) | (right; right; linarith))
  have p2 : ∀ (one : Bool) (p q x : Point), dist one x p = dist one x q ↔
      ∃ i j : Fin 4, (∀ k, forms one x p k ≤ forms one x p i) ∧
        (∀ k, forms one x q k ≤ forms one x q j) ∧ forms one x p i = forms one x q j := by
    intro one p q x
    rw [p1, p1]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hex (forms one x p)
      obtain ⟨j, hj⟩ := hex (forms one x q)
      exact ⟨i, j, (hmax _ i).2 hi, (hmax _ j).2 hj, by rw [hi, hj, h]⟩
    · rintro ⟨i, j, hi, hj, h⟩
      rw [← (hmax _ i).1 hi, ← (hmax _ j).1 hj, h]
  refine ⟨p1, p2, ?_, ?_⟩
  · intro one S p q hp hq x
    simp only [Set.mem_inter_iff, cell, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have he : dist one x p = dist one x q := le_antisymm (h1 q hq) (h2 p hp)
      obtain ⟨i, j, hi, hj, hij⟩ := (p2 one p q x).1 he
      refine ⟨i, j, hi, hj, hij, fun r hr => ?_⟩
      obtain ⟨k, hk⟩ := hex (forms one x r)
      refine ⟨k, ?_⟩
      rw [(hmax _ i).1 hi, hk, ← p1, ← p1]
      exact h1 r hr
    · rintro ⟨i, j, hi, hj, hij, hr⟩
      have dp : dist one x p = forms one x p i := by rw [p1, (hmax _ i).1 hi]
      have dq : dist one x q = forms one x q j := by rw [p1, (hmax _ j).1 hj]
      have key : ∀ r ∈ S, dist one x p ≤ dist one x r := by
        intro r hrS
        obtain ⟨k, hk⟩ := hr r hrS
        rw [dp, p1]
        exact hk.trans (hle _ k)
      refine ⟨key, fun r hrS => ?_⟩
      rw [dq, ← hij, ← dp]
      exact key r hrS
  · intro x p
    simp only [OMA.S_mo_140916.dist, rotate, if_true]
    simp
    have e1 : x.1 + x.2 - (p.1 + p.2) = (x.1 - p.1) + (x.2 - p.2) := by ring
    have e2 : x.1 - x.2 - (p.1 - p.2) = (x.1 - p.1) - (x.2 - p.2) := by ring
    rw [e1, e2]
    generalize x.1 - p.1 = a
    generalize x.2 - p.2 = b
    apply le_antisymm
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · apply le_max_of_le_left; apply le_abs.2; left; rw [abs_of_nonneg ha, abs_of_nonneg hb]
      · apply le_max_of_le_right; apply le_abs.2; left; rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
      · apply le_max_of_le_right; apply le_abs.2; right; rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
      · apply le_max_of_le_left; apply le_abs.2; right; rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith
    · exact max_le (abs_add_le a b) (abs_sub _ _)
