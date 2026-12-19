import OMAReductions.R_oeis_a000952_R1_H2_R1

namespace OMA.P_oeis_a000952_R1_H2_R1_H1

/-- Substituting `x = -d t` turns the sum into `χ(-1) · J(χ, χ)`, and `J(χ, χ⁻¹) = -χ(-1)`
(Mathlib's `jacobiSum_nontrivial_inv`). -/
theorem H1_holds : OMA.R_oeis_a000952_R1_H2_R1.H1 := by
  intro F _ _ _ hF d hd
  have hinv : (quadraticChar F)⁻¹ = quadraticChar F := (quadraticChar_isQuadratic F).inv
  have hJ : jacobiSum (quadraticChar F) (quadraticChar F) = -quadraticChar F (-1) := by
    have := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rwa [hinv] at this
  have hsub : ∑ x : F, quadraticChar F x * quadraticChar F (x + d) =
      ∑ t : F, quadraticChar F (-d * t) * quadraticChar F (-d * t + d) :=
    (Fintype.sum_bijective (fun t => -d * t) (mulLeft_bijective₀ (-d) (neg_ne_zero.mpr hd))
      (fun t => quadraticChar F (-d * t) * quadraticChar F (-d * t + d))
      (fun x => quadraticChar F x * quadraticChar F (x + d)) (fun t => rfl)).symm
  rw [hsub]
  have hd2 : quadraticChar F (-d) * quadraticChar F d = quadraticChar F (-1) := by
    rw [← map_mul]
    have : -d * d = -1 * d ^ 2 := by ring
    rw [this, map_mul, quadraticChar_sq_one' hd, mul_one]
  have hterm : ∀ t : F, quadraticChar F (-d * t) * quadraticChar F (-d * t + d) =
      quadraticChar F (-1) * (quadraticChar F t * quadraticChar F (1 - t)) := by
    intro t
    have e : -d * t + d = d * (1 - t) := by ring
    rw [e, map_mul, map_mul, ← hd2]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hj : ∑ t : F, quadraticChar F t * quadraticChar F (1 - t) =
      jacobiSum (quadraticChar F) (quadraticChar F) := rfl
  rw [hj, hJ]
  have h1 : quadraticChar F (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  linear_combination -h1

end OMA.P_oeis_a000952_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a000952_R1_H2_R1.H1 := OMA.P_oeis_a000952_R1_H2_R1_H1.H1_holds
