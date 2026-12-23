import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H3.R1.H1.R1
-- Credit: @para1lel

/-! Phase normalization for the septic case of Zhang, arXiv:2611.12830.
Scaling the roots by a seventh root of unity rotates every inverse image.
The fifth coefficient acquires the square of the same root of unity. -/

open Polynomial MeasureTheory Set

private lemma normalizePhase (z : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ 7 = 1 ∧ ∃ φ ∈ Icc (0:ℝ) (2 * Real.pi / 7),
      z * u ^ 2 = ‖z‖ * Complex.exp (φ * Complex.I) := by
  let δ := 2 * Real.pi / 7
  have hδ : 0 < δ := by unfold δ; positivity
  let k : ℤ := ⌊z.arg / δ⌋
  let t := -(k : ℝ) * δ
  have ht : z.arg + t ∈ Icc 0 δ := by
    have hlo : (k : ℝ) * δ ≤ z.arg := (le_div_iff₀ hδ).mp (Int.floor_le _)
    have hhi : z.arg < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)
    unfold t
    exact ⟨by linarith, by linarith⟩
  let w := Complex.exp (t * Complex.I)
  have hw : w ^ 7 = 1 := by
    unfold w
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (-k)]
    congr 1
    unfold t δ
    push_cast
    ring
  refine ⟨w ^ 4, by rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow],
    by rw [← pow_mul, Nat.mul_comm, pow_mul, hw, one_pow], z.arg + t, ht, ?_⟩
  have hsq : (w ^ 4) ^ 2 = w := by rw [← pow_mul, show 4 * 2 = 7 + 1 from rfl, pow_succ, hw, one_mul]
  rw [hsq, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]

private lemma inverse_length (F : ℂ[X]) (hF : F.natDegree = 7) (u : ℂ)
    (hu : ‖u‖ = 1) (hroot : u ^ 7 = 1) (S : Set ℂ) :
    μH[1] ((F.scaleRoots u).eval ⁻¹' S) = μH[1] (F.eval ⁻¹' S) := by
  have hiso : Isometry (fun x : ℂ => u * x) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul]
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have he : ∀ x, (F.scaleRoots u).eval (u * x) = F.eval x := by
    intro x
    rw [scaleRoots_eval_mul, hF, hroot, one_mul]
  have him : (F.scaleRoots u).eval ⁻¹' S = (fun x => u * x) '' (F.eval ⁻¹' S) := by
    ext z
    constructor
    · intro hz
      refine ⟨u⁻¹ * z, ?_, mul_inv_cancel_left₀ hne z⟩
      rw [mem_preimage, ← he, mul_inv_cancel_left₀ hne]
      exact hz
    · rintro ⟨x,hx,rfl⟩
      rw [mem_preimage, he]
      exact hx
  rw [him, hiso.hausdorffMeasure_image (.inl zero_le_one)]

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro F hm hd hc
  obtain ⟨u, hu, hroot, φ, hφ, hp⟩ := normalizePhase (F.coeff 5)
  have hn (j : ℕ) : ‖(F.scaleRoots u).coeff j‖ = ‖F.coeff j‖ := by
    rw [coeff_scaleRoots, norm_mul, norm_pow, hu, one_pow, mul_one]
  refine ⟨F.scaleRoots u, (monic_scaleRoots_iff u).mpr hm, (natDegree_scaleRoots F u).trans hd,
    by rw [coeff_scaleRoots, hc, zero_mul], ?_, fun j _ => hn j, φ, hφ, ?_⟩
  · simp only [inverse_length F hd u hu hroot]
  · rw [hn, coeff_scaleRoots, hd]
    exact hp

