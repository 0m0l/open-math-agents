import OMAStatements.S_mo_78205
import Mathlib

namespace OMA.H78205
open OMA.S_mo_78205

lemma expand {n : ℕ} (a c x : Fin n → ℝ) (i : Fin n) :
    ∑ j, a j * (axis x i j - c j) ^ 2 =
      (∑ j, a j * c j ^ 2) + (a i * x i ^ 2 - 2 * a i * x i * c i) := by
  have : ∀ j, a j * (axis x i j - c j) ^ 2 =
      a j * c j ^ 2 + (if j = i then a i * x i ^ 2 - 2 * a i * x i * c i else 0) := by
    intro j
    unfold axis
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end OMA.H78205

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  open OMA.S_mo_78205 OMA.H78205 in
  intro n x u hx hu
  constructor
  · rintro ⟨a, c, t, r, hr, ha, H⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j ^ 2, ha, fun i => ⟨(H i).1, ?_, ?_⟩⟩
    · have h1 := (H i).2.1
      rw [expand] at h1
      linarith
    · intro j
      have := (H i).2.2 j
      linarith
  · rintro ⟨a, b, t, s, ha, H⟩
    have hc : ∀ j, a j * (-(b j) / a j) = -(b j) := fun j => by
      field_simp [(ha j).ne']
    set c : Fin (n+1) → ℝ := fun j => -(b j) / a j with hcdef
    have hbc : ∀ j, b j = -(a j * c j) := fun j => by simp only [hcdef]; rw [hc]; ring
    have hsum : ∀ i, ∑ j, a j * (axis x i j - c j) ^ 2 = s + ∑ j, a j * c j ^ 2 := by
      intro i
      rw [expand]
      have := (H i).2.1
      rw [hbc i] at this
      linarith
    refine ⟨a, c, t, s + ∑ j, a j * c j ^ 2, ?_, ha, fun i => ⟨(H i).1, hsum i, fun j => ?_⟩⟩
    · have : ∃ j, u 0 j ≠ 0 := by
        by_contra hne
        push_neg at hne
        have := hu 0
        simp [hne] at this
      obtain ⟨j, hj⟩ := this
      rw [← hsum 0]
      have h1 : a j * (axis x 0 j - c j) = t 0 * u 0 j := by
        have := (H 0).2.2 j
        rw [hbc j] at this
        linarith
      have h2 : axis x 0 j - c j ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact (mul_ne_zero (H 0).1.ne' hj) h1.symm
      have h3 : 0 < a j * (axis x 0 j - c j) ^ 2 := mul_pos (ha j) (by positivity)
      exact lt_of_lt_of_le h3 (Finset.single_le_sum (f := fun j => a j * (axis x 0 j - c j) ^ 2)
        (fun k _ => by have := ha k; positivity) (Finset.mem_univ j))
    · have := (H i).2.2 j
      rw [hbc j] at this
      linarith
