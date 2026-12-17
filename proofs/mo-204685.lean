import OMAStatements.S_mo_204685
import Mathlib

namespace OMA.MO204685

open scoped TensorProduct

noncomputable def u (g : Multiplicative (ℤ × ℤ)) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun _ j => if j = 0 then ((Multiplicative.toAdd g).1 : ℚ) else ((Multiplicative.toAdd g).2 : ℚ)

theorem u_mul (s t : Multiplicative (ℤ × ℤ)) : u (s * t) = u s + u t := by
  funext i j
  show u (s * t) i j = u s i j + u t i j
  unfold u
  by_cases hj : j = 0
  · simp [hj, toAdd_mul]
  · simp [hj, toAdd_mul]

noncomputable def B : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun P Q => P 0 0 * Q 0 1)
    (fun P P' Q => by
      show (P + P') 0 0 * Q 0 1 = P 0 0 * Q 0 1 + P' 0 0 * Q 0 1
      rw [Matrix.add_apply, add_mul])
    (fun c P Q => by
      show (c • P) 0 0 * Q 0 1 = c • (P 0 0 * Q 0 1)
      rw [Matrix.smul_apply, smul_mul_assoc])
    (fun P Q Q' => by
      show P 0 0 * (Q + Q') 0 1 = P 0 0 * Q 0 1 + P 0 0 * Q' 0 1
      rw [Matrix.add_apply, mul_add])
    (fun c P Q => by
      show P 0 0 * (c • Q) 0 1 = c • (P 0 0 * Q 0 1)
      rw [Matrix.smul_apply, mul_smul_comm])

theorem B_apply (P Q : Matrix (Fin 2) (Fin 2) ℚ) : B P Q = P 0 0 * Q 0 1 := rfl

theorem no_f (m : ℕ) (hm : m = 1 ∨ m = 2)
    (f : Multiplicative (ℤ × ℤ) → Matrix (Fin 2) (Fin 2) ℚ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℚ)
    (hf : ∀ s t, m • (u s ⊗ₜ[ℤ] u t) = f t - f (s * t) + f s) : False := by
  have h1 := hf (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))
  have h2 := hf (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
  rw [mul_comm (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))] at h2
  have h3 : m • (u (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ⊗ₜ[ℤ] u (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))) =
      m • (u (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) ⊗ₜ[ℤ] u (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))) := by
    rw [h1, h2]
    abel
  have h4 := congrArg (TensorProduct.lift B) h3
  rw [map_nsmul, map_nsmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, B_apply, B_apply] at h4
  have e1 : u (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 0 0 = 1 := by simp [u]
  have e2 : u (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) 0 1 = 1 := by simp [u]
  have e3 : u (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) 0 0 = 0 := by simp [u]
  rw [e1, e2, e3] at h4
  rcases hm with rfl | rfl
  · simp at h4
  · simp at h4

end OMA.MO204685

theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  intro G A ρ
  have conj : ∀ (s : G) (X : A), (ρ s : A) * X * ((ρ s)⁻¹ : A) = X := by
    intro s X
    simp [ρ]
  refine ⟨OMA.MO204685.u, ?_, ?_⟩
  · intro s t
    rw [conj]
    exact OMA.MO204685.u_mul s t
  · rintro m hm ⟨f, hf⟩
    refine OMA.MO204685.no_f m hm f ?_
    intro s t
    have h := hf s t
    rw [conj] at h
    exact h
