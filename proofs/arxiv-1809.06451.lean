import OMAStatements.S_arxiv_1809_06451
import Mathlib

namespace OMA.S_arxiv_1809_06451

private theorem w_main : ∀ q : ℕ, 3 ≤ q →
    StrictAntiOn (target q) (Set.Ici (q : ℝ)) ∧
    target q q = 1 + 1 / ((q : ℝ) ^ 2 - q - 1) := by
  intro q hq
  have hqr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have htarget_eq : ∀ k : ℝ, (q : ℝ) ≤ k →
      target q k = ((q : ℝ) - 1) / (q : ℝ) * (k ^ 2 / (k ^ 2 - 2 * k + (q : ℝ) - 1)) := by
    intro k hk
    have hkpos : 0 < k := by linarith
    have hden : 0 < k ^ 2 - 2 * k + (q : ℝ) - 1 := by nlinarith
    have hden2 : k - (k - (q : ℝ) + 1) / k - 1 = (k ^ 2 - 2 * k + (q : ℝ) - 1) / k := by
      field_simp
      ring
    unfold target
    rw [hden2]
    field_simp
  constructor
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    rw [htarget_eq a ha, htarget_eq b hb]
    have hcoef : 0 < ((q : ℝ) - 1) / (q : ℝ) := div_pos (by linarith) hqpos
    refine mul_lt_mul_of_pos_left ?_ hcoef
    have hda : 0 < a ^ 2 - 2 * a + (q : ℝ) - 1 := by nlinarith
    have hdb : 0 < b ^ 2 - 2 * b + (q : ℝ) - 1 := by nlinarith
    rw [div_lt_div_iff₀ hdb hda]
    have hdiff : a ^ 2 * (b ^ 2 - 2 * b + (q : ℝ) - 1) - b ^ 2 * (a ^ 2 - 2 * a + (q : ℝ) - 1) =
        (b - a) * ((a - ((q : ℝ) - 1)) * b + (b - ((q : ℝ) - 1)) * a) := by ring
    have hpos : 0 < (b - a) * ((a - ((q : ℝ) - 1)) * b + (b - ((q : ℝ) - 1)) * a) := by
      have h1 : 0 < b - a := by linarith
      have h2 : 0 < (a - ((q : ℝ) - 1)) * b + (b - ((q : ℝ) - 1)) * a := by nlinarith
      exact mul_pos h1 h2
    linarith
  · rw [htarget_eq q le_rfl]
    have hden1 : (q : ℝ) ^ 2 - 2 * (q : ℝ) + (q : ℝ) - 1 = (q : ℝ) ^ 2 - (q : ℝ) - 1 := by ring
    have hdenpos : 0 < (q : ℝ) ^ 2 - (q : ℝ) - 1 := by nlinarith
    have hden_ne : (q : ℝ) ^ 2 - (q : ℝ) - 1 ≠ 0 := hdenpos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hqpos.ne'
    rw [hden1, div_mul_div_comm, div_eq_iff (mul_ne_zero hq_ne hden_ne), add_mul, one_mul,
      mul_comm (q : ℝ), ← mul_assoc, div_mul_cancel₀ _ hden_ne]
    ring

end OMA.S_arxiv_1809_06451

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451.main := OMA.S_arxiv_1809_06451.w_main
