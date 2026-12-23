import OMAStatements.S_mo_335396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335396.main := by
  intro n ε hε q R W D
  have h1 : ∀ ξ h i j, D ξ h i j = q ξ * h i j := by
    intro ξ h i j
    simp only [D, R, W, q, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨h1, ⟨?_, ?_⟩, ?_⟩
  · intro H i
    by_contra hi
    have hei : ε i = -1 := (hε i).resolve_left hi
    have hξ : (Pi.single i (1:ℝ) : Fin n → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp at this
    have hne : (fun _ _ => (1:ℝ) : Fin n → Fin n → ℝ) ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 i) i
      simp at this
    have hq : q (Pi.single i (1:ℝ) : Fin n → ℝ) = -1 := by
      simp [q, Pi.single_apply, hei]
    have := H _ hξ (fun _ _ => (1:ℝ)) (fun _ _ => rfl) hne
    simp [h1, hq] at this <;> nlinarith [this]
  · intro hall ξ hξ h hs hne
    simp only [h1]
    obtain ⟨a, b, hab⟩ : ∃ a b, h a b ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hne
      funext a b
      exact hc a b
    obtain ⟨k, hk⟩ : ∃ k, ξ k ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hξ (funext hc)
    have hq : 0 < q ξ := by
      have e : ∀ k, ε k * ξ k ^ 2 = ξ k ^ 2 := by
        intro k
        rw [hall k]
        ring
      simp only [q, e]
      exact Finset.sum_pos' (fun k _ => sq_nonneg _)
        ⟨k, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))⟩
    have key : ∀ a b, h a b * (q ξ * h a b) = q ξ * (h a b) ^ 2 := by
      intro a b
      ring
    simp only [key]
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => mul_nonneg hq.le (sq_nonneg _))) ⟨a, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun b _ => mul_nonneg hq.le (sq_nonneg _)) ⟨b, Finset.mem_univ _, ?_⟩
    exact mul_pos hq (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hab)))
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i ≠ j := by
      rintro rfl
      rw [hi] at hj
      norm_num at hj
    refine ⟨fun k => if k = i ∨ k = j then (1:ℝ) else 0, ?_, ?_⟩
    · intro h0
      have := congrFun h0 i
      simp at this
    · simp only [q]
      rw [Finset.sum_eq_add i j hij]
      · simp [hi, hj, hij, hij.symm]
      · intro c _ hc
        simp [hc.1, hc.2]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro h
        exact absurd (Finset.mem_univ _) h
