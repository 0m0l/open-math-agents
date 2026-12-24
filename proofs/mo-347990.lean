import OMAStatements.S_mo_347990
import Mathlib

open OMA.S_mo_347990

private lemma two_mul_dimA (g : ℕ) : 2 * dimA g = g * (g + 1) := by
  unfold dimA
  have hev : 2 ∣ g * (g + 1) := by
    rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' hev

theorem OMA.solution : type_of% @OMA.S_mo_347990.main := by
  refine ⟨?_, by decide, ?_, ?_, by decide⟩
  · -- 1. Codimension formula 2*(dimA g - dimM g) = (g-2)*(g-3) and exact classifications
    intro g hg
    have hA := two_mul_dimA g
    have hpoly : g * (g + 1) = 2 * (3 * g - 3) + (g - 2) * (g - 3) := by
      cases g with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ k =>
          cases k with
          | zero => decide
          | succ r =>
            have h1 : r + 3 - 2 = r + 1 := by omega
            have h2 : r + 3 - 3 = r := by omega
            have h3 : 3 * (r + 3) - 3 = 3 * r + 6 := by omega
            rw [h1, h2, h3]; ring
    have hle : dimM g ≤ dimA g := by unfold dimM; omega
    have hcod : 2 * (dimA g - dimM g) = (g - 2) * (g - 3) := by unfold dimM; omega
    refine ⟨hle, hcod, ?_, ?_, ?_⟩
    · constructor
      · intro heq
        have h0 : (g - 2) * (g - 3) = 0 := by omega
        rcases mul_eq_zero.mp h0 with h | h <;> omega
      · rintro (rfl | rfl) <;> decide
    · constructor
      · intro h1
        have h2 : (g - 2) * (g - 3) = 2 := by omega
        have hle5 : g < 5 := by
          by_contra hge
          have : 6 ≤ (g - 2) * (g - 3) := Nat.mul_le_mul (by omega : 3 ≤ g - 2) (by omega : 2 ≤ g - 3)
          omega
        interval_cases g <;> omega
      · rintro rfl; decide
    · constructor
      · intro hlt
        have hgt : 2 < (g - 2) * (g - 3) := by omega
        by_contra hnot
        have hle4 : g ≤ 4 := by omega
        interval_cases g <;> omega
      · intro h5
        have : 6 ≤ (g - 2) * (g - 3) := Nat.mul_le_mul (by omega : 3 ≤ g - 2) (by omega : 2 ≤ g - 3)
        omega
  · -- 2. Diagonal period matrix τ • I_g is symmetric with positive-definite Im Ω
    intro g τ hg hτ Ω
    refine ⟨by simp [Ω], fun v hv ↦ ?_⟩
    have hsum : ∑ i : Fin g, ∑ j : Fin g, v i * (Ω i j).im * v j = τ.im * ∑ i : Fin g, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [Ω]; ring
      · intro j _ hne; simp [Ω, Matrix.one_apply_ne hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    have hne : ∃ i : Fin g, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    have hsq_pos : 0 < ∑ i : Fin g, (v i) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀))
    exact mul_pos hτ hsq_pos
  · -- 3. Injectivity of τ ↦ τ • I_g
    intro g τ₁ τ₂ hg h
    have := congrArg (fun M : Matrix (Fin g) (Fin g) ℂ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) h
    simpa using this
