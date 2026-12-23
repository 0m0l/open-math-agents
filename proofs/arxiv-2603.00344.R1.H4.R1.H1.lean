import OMAReductions.R_arxiv_2603_00344_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2603_00344_R1_H4_R1.H1 := by
  intro b r x₀ N D θ p Y P hyp
  obtain ⟨hb,hr,hN,hm,hn,term,step⟩ := hyp
  have stop (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ b) :
      Real.exp (-(∫ z in x..b, θ z)) ≤ P n x :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg hxb (fun z _ => hn z)))).trans (term n x hx hxb)
  suffices ∀ n : ℕ, ∀ x : ℝ, x₀ ≤ x → x ≤ b → 0 ≤ x+n*r →
      Real.exp (-(∫ z in x..b, θ z)) ≤ P n x from this N x₀ le_rfl hb hN
  intro n
  induction n with
  | zero =>
    intro x h hx h0
    exact stop 0 x (by simpa using h0) hx
  | succ n ih =>
    intro x hx hxb h0
    by_cases h : 0 ≤ x
    · exact stop _ x h hxb
    push_cast at h0
    obtain ⟨hi,hs,hstep⟩ := step x hx (lt_of_not_ge h)
    apply le_trans _ (hstep n)
    apply le_trans (le_mul_of_one_le_right (Real.exp_pos _).le hs)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i hmem
    obtain ⟨hp,hy,hyb⟩ := hi i hmem
    have hxy : x ≤ Y i x := by linarith
    have bound := ih (Y i x) (hx.trans hxy) hyb (by linarith)
    rw [mul_left_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) bound) hp
    have mono : (∫ _z in x..Y i x, θ x) ≤ ∫ z in x..Y i x, θ z :=
      intervalIntegral.integral_mono_on hxy intervalIntegrable_const
        hm.intervalIntegrable (fun z hz => hm hz.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at mono
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable (b := Y i x)) hm.intervalIntegrable]
    linarith
