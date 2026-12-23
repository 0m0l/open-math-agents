import OMAStatements.S_mo_364448
import Mathlib

-- Credit: @pankajarm


open MeasureTheory

theorem x216d_tele (g : ℝ → ℝ → ℝ) (hg : ∀ a b c, g a b + g b c = g a c) :
    ∀ (m : ℕ) (x : Fin (m + 1) → ℝ),
      ∑ i : Fin m, g (x i.castSucc) (x i.succ) = g (x 0) (x (Fin.last m)) := by
  intro m
  induction m with
  | zero =>
    intro x
    have := hg (x 0) (x 0) (x 0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0]; linarith
  | succ m ih =>
    intro x
    rw [Fin.sum_univ_castSucc]
    have := ih (fun j => x j.castSucc)
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [this, Fin.castSucc_zero]
    exact hg _ _ _

theorem x216d_perm (g : ℝ → ℝ → ℝ) (hg : ∀ a b c, g a b + g b c = g a c)
    (m : ℕ) (x : Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin m)) :
    ∑ i : Fin m, g (x (σ i).castSucc) (x (σ i).succ) = g (x 0) (x (Fin.last m)) := by
  rw [Equiv.sum_comp σ (fun i => g (x i.castSucc) (x i.succ))]
  exact x216d_tele g hg m x

theorem OMA.solution : type_of% @OMA.S_mo_364448.main := by
  refine ⟨?_, ?_⟩
  · intro m x κ σ hκ
    refine ⟨?_, ?_, ?_⟩
    · exact x216d_perm (fun a b => b - a) (fun a b c => by ring) m x σ
    · exact x216d_perm (fun a b => ∫ s in a..b, κ s)
        (fun a b c => intervalIntegral.integral_add_adjacent_intervals
          (hκ.intervalIntegrable _ _) (hκ.intervalIntegrable _ _)) m x σ
    · have hc : Continuous (fun s => |κ s|) := continuous_abs.comp hκ
      exact x216d_perm (fun a b => ∫ s in a..b, |κ s|)
        (fun a b c => intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)) m x σ
  · intro m x c σ
    have hi : ∀ a b : ℝ, ∫ _s in a..b, c = c * (b - a) := by
      intro a b
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine ⟨fun i => hi _ _, ?_⟩
    simp only [hi]
    rw [← Finset.mul_sum]
    congr 1
    exact x216d_perm (fun a b => b - a) (fun a b c => by ring) m x σ
