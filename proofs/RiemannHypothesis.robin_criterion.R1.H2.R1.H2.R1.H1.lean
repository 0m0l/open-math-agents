import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1
import Mathlib

/-
Failure of the Riemann hypothesis gives a zeta zero rho with 1/2 < re rho < 1.

Mathlib's RiemannHypothesis says every zero s that is not a trivial zero -2(n+1) and is
not 1 has real part 1/2. If it fails, take such an s with re s ≠ 1/2.
* If re s > 1/2, then re s < 1 because zeta has no zeros with re ≥ 1
  (riemannZeta_ne_zero_of_one_le_re), so rho = s works.
* If re s < 1/2, put t = 1 - s (so re t > 1/2). The functional equation
  riemannZeta_one_sub at t gives 0 = ζ s = 2 (2π)^(-t) Γ(t) cos(π t / 2) ζ(t).
  Here (2π)^(-t) ≠ 0, Γ(t) ≠ 0 (re t > 0), and cos(π t / 2) = 0 would force
  t = 2k + 1 with k ≥ 1 (s ≠ 0 since ζ 0 = -1/2), making s = -2k a trivial zero.
  Hence ζ t = 0, and re t < 1 as before, so rho = 1 - s works.
-/

-- Credit: @TKainZero

open Complex

namespace OMA.Proof_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1_H1

lemma re_lt_one {s : ℂ} (h : riemannZeta s = 0) : s.re < 1 := by
  by_contra h1
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) h

lemma reflect {s : ℂ} (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1))
    (hre : s.re < 1 / 2) : riemannZeta (1 - s) = 0 := by
  set t := 1 - s with ht
  have hs : s = 1 - t := by rw [ht]; ring
  have htre : (1 : ℝ) / 2 < t.re := by rw [ht, sub_re, one_re]; linarith
  have hneg : ∀ n : ℕ, t ≠ -n := by
    intro n hn
    have h1 := congrArg Complex.re hn
    rw [neg_re, natCast_re] at h1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, riemannZeta_zero] at hz; norm_num at hz
  have ht1 : t ≠ 1 := by
    intro h1; apply hs0; rw [hs, h1]; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfe := riemannZeta_one_sub hneg ht1
  rw [← hs, hz] at hfe
  have hpow : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 := by
    intro h
    rw [cpow_eq_zero_iff] at h
    exact mul_ne_zero two_ne_zero hpi h.1
  have hG : Gamma t ≠ 0 := Gamma_ne_zero hneg
  have hcos : cos (Real.pi * t / 2) ≠ 0 := by
    intro hc
    rw [cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hk2 : (Real.pi : ℂ) * t = Real.pi * (2 * k + 1) := by linear_combination 2 * hk
    have htk : t = 2 * k + 1 := mul_left_cancel₀ hpi hk2
    have hkre := congrArg Complex.re htk
    simp at hkre
    have hk0 : (0 : ℤ) ≤ k := by
      have : (-1 : ℝ) < k := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast this
      omega
    have hkne : k ≠ 0 := by
      rintro rfl
      apply hs0; rw [hs, htk]; push_cast; ring
    lift k to ℕ using hk0
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    apply htriv
    refine ⟨m, ?_⟩
    rw [hs, htk]; push_cast; ring
  have h0 := hfe.symm
  simpa [hpow, hG, hcos] using h0

end OMA.Proof_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1_H1

open OMA.Proof_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1_H2_R1.H1 := by
  intro hRH
  simp only [RiemannHypothesis, not_forall] at hRH
  obtain ⟨s, hz, htriv, hs1, hre⟩ := hRH
  rcases lt_or_gt_of_ne hre with h | h
  · exact ⟨1 - s, reflect hz htriv h, by rw [sub_re, one_re]; linarith,
      re_lt_one (reflect hz htriv h)⟩
  · exact ⟨s, hz, h, re_lt_one hz⟩
