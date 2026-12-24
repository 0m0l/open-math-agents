import OMAStatements.S_mo_380931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380931.main := by
  open OMA.S_mo_380931 in
  have hR : ∀ t : ℝ, ReturnTime t ↔ phase t = 1 := by
    intro t
    unfold ReturnTime phase
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      have h := hm 0
      simp only [zero_add] at h
      exact ⟨m, by rw [h]; simp⟩
    · rintro ⟨n, hn⟩
      have h := mul_right_cancel₀ Complex.two_pi_I_ne_zero hn
      have h' : t = n := by exact_mod_cast h
      exact ⟨n, fun s => by rw [h']⟩
  have hP : ∀ t : ℝ, OMA.S_mo_380931.Peak t ↔ OMA.S_mo_380931.phase t = 1 := by
    intro t
    constructor
    · intro h
      by_contra hne
      have hn : ‖OMA.S_mo_380931.phase t‖ = 1 := by
        unfold OMA.S_mo_380931.phase
        have : (t : ℂ) * (2 * Real.pi * Complex.I) = ((t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      obtain ⟨N, hN⟩ := h (2 / ‖OMA.S_mo_380931.phase t - 1‖)
      apply absurd hN (not_lt.mpr _)
      unfold OMA.S_mo_380931.traceSum
      rw [geom_sum_eq hne, norm_div]
      gcongr
      calc _ ≤ ‖OMA.S_mo_380931.phase t ^ N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hn]; norm_num
    · intro h B
      obtain ⟨N, hN⟩ := exists_nat_gt B
      refine ⟨N, ?_⟩
      unfold OMA.S_mo_380931.traceSum
      simpa [h] using hN
  refine ⟨fun t => (hP t).trans (hR t).symm, 1, one_pos, ?_, ?_⟩
  · rw [hP, ← hR]
    exact ⟨1, fun s => by simp⟩
  · exact ⟨1, fun s => by simp⟩
