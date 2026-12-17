import OMAReductions.R_Erdos462_erdos_462_R1_H1_R1

open Complex in
theorem OMA.solution : OMA.R_Erdos462_erdos_462_R1_H1_R1.H3 := by
  intro z hz hn h0
  have hre : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at h0
    norm_num at h0
  have h1 : 1 - z ≠ 1 := by
    intro h; apply hz0; linear_combination -h
  refine ⟨h1, ?_⟩
  have key := riemannZeta_one_sub hre h1
  rw [sub_sub_cancel, h0] at key
  have hG : Gamma (1 - z) ≠ 0 := Gamma_ne_zero hre
  have hP : (2 * (Real.pi : ℂ)) ^ (-(1 - z)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not
    intro h; exfalso
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact this (by linear_combination h / 2)
  have hC : cos (Real.pi * (1 - z) / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp hc
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hzk : z = -2 * (k : ℂ) := by
      have : (Real.pi : ℂ) * ((1 - z) - (2 * k + 1)) = 0 := by linear_combination 2 * hk
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hpi
      · linear_combination -h
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have := congrArg Complex.re hzk
      simp at this
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith
    · subst hk0; simp at hzk; exact hz0 hzk
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      apply hn m
      rw [hzk]; push_cast; ring
  have : (2 : ℂ) * (2 * (Real.pi:ℂ)) ^ (-(1 - z)) * Gamma (1 - z) * cos (Real.pi * (1 - z) / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hP) hG) hC
  exact (mul_eq_zero.mp key.symm).resolve_left this
