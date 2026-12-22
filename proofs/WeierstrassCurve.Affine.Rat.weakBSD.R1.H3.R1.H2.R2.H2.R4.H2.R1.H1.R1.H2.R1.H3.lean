import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @tharunekam
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro w hw
  let S : Finset GaussianInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}
  have coord (a b : ℤ) (h : a ^ 2 + b ^ 2 = 1) :
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
    have al : -1 ≤ a := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
    have au : a ≤ 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
    have bl : -1 ≤ b := by nlinarith [sq_nonneg (b + 1), sq_nonneg a]
    have bu : b ≤ 1 := by nlinarith [sq_nonneg (b - 1), sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at *
  have inside (z : GaussianInt) (hz : z.norm = 1) : z ∈ S := by
    obtain ⟨a, b⟩ := z
    have formula : a ^ 2 + b ^ 2 = (⟨a, b⟩ : GaussianInt).norm := by
      rw [Zsqrtd.norm]
      ring
    rcases coord a b (formula.trans hz) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp [S]
  have norm_one (z : GaussianInt) (hz : z ∈ S) : z.norm = 1 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  have card : S.card = 4 := by
    dsimp only [S]
    decide
  calc
    (∑' z : GaussianInt, if z.norm = 1 then w z else 0) =
        ∑ z ∈ S, if z.norm = 1 then w z else 0 := by
      apply tsum_eq_sum
      intro z hz
      exact if_neg (fun hn => hz (inside z hn))
    _ = ∑ _z ∈ S, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hn := norm_one z hz
      rw [if_pos hn]
      obtain ⟨u, rfl⟩ := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp hn
      exact hw u
    _ = 4 := by simp [card]
