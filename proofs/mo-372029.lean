import OMAStatements.S_mo_372029
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OMA.SobolevProof

open OMA.S_mo_372029

private noncomputable def weighted {N : ℕ} (w : Fin N → ℝ) (s : ℝ)
    (c : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun k => w k ^ s * c k)

private theorem sum_sq {N : ℕ} (w : Fin N → ℝ) (hw : ∀ k, 0 < w k)
    (s : ℝ) (c : Fin N → ℝ) :
    (∑ k, (w k ^ s * c k) ^ 2) = ∑ k, w k ^ (2 * s) * (c k) ^ 2 := by
  apply Finset.sum_congr rfl
  intro k _
  rw [two_mul, Real.rpow_add (hw k), mul_pow, pow_two (w k ^ s)]

private theorem norm_weighted {N : ℕ} (w : Fin N → ℝ) (hw : ∀ k, 0 < w k)
    (s : ℝ) (c : Fin N → ℝ) :
    homSobolevNorm w s c = ‖weighted w s c‖ := by
  rw [EuclideanSpace.norm_eq, homSobolevNorm]
  simp only [weighted, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  rw [sum_sq w hw]

end OMA.SobolevProof

open OMA.SobolevProof OMA.S_mo_372029 in
theorem OMA.solution : type_of% @OMA.S_mo_372029.main := by
  intro N w hw s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rw [norm_weighted w hw, norm_eq_zero]
    constructor
    · intro h
      funext k
      have hk : w k ^ s * c k = 0 := by
        simpa [weighted] using congrFun (congrArg WithLp.ofLp h) k
      exact (mul_eq_zero.mp hk).resolve_left (Real.rpow_pos_of_pos (hw k) _).ne'
    · rintro rfl
      simp [weighted] <;> rfl
  · intro a c
    have h : weighted w s (a • c) = a • weighted w s c := by
      unfold weighted
      rw [← WithLp.toLp_smul]
      congr 1
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [norm_weighted w hw, h, norm_smul, Real.norm_eq_abs]
  · intro c d
    have h : weighted w s (c + d) = weighted w s c + weighted w s d := by
      unfold weighted
      rw [← WithLp.toLp_add]
      congr 1
      funext k
      simp only [Pi.add_apply, mul_add]
    simpa only [norm_weighted w hw, h] using norm_add_le (weighted w s c) (weighted w s d)
  · intro s₁ s₂ c
    have hsum : (∑ k, w k ^ (2 * ((s₁ + s₂) / 2)) * (c k) ^ 2) =
        ∑ k, (w k ^ s₁ * c k) * (w k ^ s₂ * c k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show 2 * ((s₁ + s₂) / 2) = s₁ + s₂ by ring, Real.rpow_add (hw k)]
      ring
    unfold homSobolevNorm
    rw [hsum, Real.sq_sqrt]
    · simpa only [sum_sq w hw] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun k => w k ^ s₁ * c k) (fun k => w k ^ s₂ * c k)
    · rw [← hsum]
      exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)
