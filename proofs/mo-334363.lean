import OMAStatements.S_mo_334363
import Mathlib

namespace OMA.MO334363

open OMA.S_mo_334363

noncomputable def G (f : ℝ → ℝ) (η : ℝ) : ℝ := (1 + η ^ 2) ^ 2 * iteratedDeriv 2 f η

noncomputable def G1 (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  (1 + η ^ 2) ^ 2 * iteratedDeriv 3 f η + 4 * η * (1 + η ^ 2) * iteratedDeriv 2 f η

theorem hasDerivAt_sq (η : ℝ) : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * η) η := by
  have h := ((hasDerivAt_id η).pow 2).const_add 1
  exact h.congr_deriv (by simp)

theorem hasDerivAt_w (η : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (4 * η * (1 + η ^ 2)) η := by
  have h := (hasDerivAt_sq η).pow 2
  exact h.congr_deriv (by simp; ring)

theorem hasDerivAt_v (η : ℝ) :
    HasDerivAt (fun x : ℝ => 4 * x * (1 + x ^ 2)) (4 * (1 + 3 * η ^ 2)) η := by
  have h := ((hasDerivAt_id η).const_mul 4).mul (hasDerivAt_sq η)
  exact h.congr_deriv (by simp; ring)

theorem hG (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (η : ℝ) : HasDerivAt (G f) (G1 f η) η := by
  have d2 : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf.differentiable_iteratedDeriv 2 (by exact_mod_cast (by norm_num : (2 : ℕ) < 4))
  have h := (hasDerivAt_w η).mul (d2 η).hasDerivAt
  rw [← iteratedDeriv_succ] at h
  exact h.congr_deriv (by unfold G1; ring)

theorem hG1 (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (η : ℝ) : HasDerivAt (G1 f) (L f η) η := by
  have d2 : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf.differentiable_iteratedDeriv 2 (by exact_mod_cast (by norm_num : (2 : ℕ) < 4))
  have d3 : Differentiable ℝ (iteratedDeriv 3 f) :=
    hf.differentiable_iteratedDeriv 3 (by exact_mod_cast (by norm_num : (3 : ℕ) < 4))
  have h := ((hasDerivAt_w η).mul (d3 η).hasDerivAt).add
    ((hasDerivAt_v η).mul (d2 η).hasDerivAt)
  rw [← iteratedDeriv_succ, ← iteratedDeriv_succ] at h
  exact h.congr_deriv (by unfold L; ring)

theorem part1 (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) :
    (∀ η, L f η = 0) ↔
      ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A * η + B) / (1 + η ^ 2) ^ 2 := by
  constructor
  · intro hL
    have hc1 : ∀ x y, G1 f x = G1 f y :=
      is_const_of_deriv_eq_zero (fun η => (hG1 f hf η).differentiableAt)
        (fun η => by rw [(hG1 f hf η).deriv, hL η])
    have hH : ∀ η, HasDerivAt (fun x => G f x - G1 f 0 * x) 0 η := by
      intro η
      have h := (hG f hf η).sub ((hasDerivAt_id η).const_mul (G1 f 0))
      exact h.congr_deriv (by rw [hc1 η 0]; simp)
    have hc0 : ∀ x y, G f x - G1 f 0 * x = G f y - G1 f 0 * y :=
      is_const_of_deriv_eq_zero (fun η => (hH η).differentiableAt) (fun η => (hH η).deriv)
    refine ⟨G1 f 0, G f 0, fun η => ?_⟩
    have hpos : (0 : ℝ) < (1 + η ^ 2) ^ 2 := by positivity
    rw [eq_div_iff (ne_of_gt hpos)]
    have h := hc0 η 0
    unfold G at h ⊢
    linarith
  · rintro ⟨A, B, h⟩
    have hGeq : G f = fun η => A * η + B := by
      funext η
      have hpos : (0 : ℝ) < (1 + η ^ 2) ^ 2 := by positivity
      unfold G
      rw [h η, mul_div_cancel₀ _ (ne_of_gt hpos)]
    have hlin : ∀ η, HasDerivAt (G f) A η := by
      intro η
      rw [hGeq]
      have h := ((hasDerivAt_id η).const_mul A).add_const B
      exact h.congr_deriv (by simp)
    have hG1eq : G1 f = fun _ => A := by
      funext η
      exact (hG f hf η).unique (hlin η)
    intro η
    have h1 := hG1 f hf η
    rw [hG1eq] at h1
    exact h1.unique (hasDerivAt_const η A)

noncomputable def f0 : ℝ → ℝ := fun η => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))

theorem f0_contDiff : ContDiff ℝ 4 f0 := by
  unfold f0
  have hden : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
  exact contDiff_const.mul (Real.contDiff_arctan.add
    (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) hden))

theorem f0_deriv (η : ℝ) : HasDerivAt f0 (4 / Real.pi / (1 + η ^ 2) ^ 2) η := by
  have hden : 1 + η ^ 2 ≠ 0 := by positivity
  have hq : HasDerivAt (fun x : ℝ => x / (1 + x ^ 2))
      ((1 * (1 + η ^ 2) - η * (2 * η)) / (1 + η ^ 2) ^ 2) η :=
    (hasDerivAt_id η).div (hasDerivAt_sq η) hden
  have h := ((Real.hasDerivAt_arctan η).add hq).const_mul (2 / Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  exact h.congr_deriv (by field_simp; ring)

theorem f0_deriv2 (η : ℝ) :
    HasDerivAt (fun x : ℝ => 4 / Real.pi / (1 + x ^ 2) ^ 2)
      (-(16 / Real.pi) * η / (1 + η ^ 2) ^ 3) η := by
  have hden : (1 + η ^ 2) ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const η (4 / Real.pi)).div (hasDerivAt_w η) hden
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : 1 + η ^ 2 ≠ 0 := by positivity
  exact h.congr_deriv (by field_simp; ring)

theorem f0_second (η : ℝ) : iteratedDeriv 2 f0 η = -(16 / Real.pi) * η / (1 + η ^ 2) ^ 3 := by
  have h1 : deriv f0 = fun x : ℝ => 4 / Real.pi / (1 + x ^ 2) ^ 2 :=
    funext (fun x => (f0_deriv x).deriv)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1]
  exact (f0_deriv2 η).deriv

theorem main' :
    (∀ f : ℝ → ℝ, ContDiff ℝ 4 f →
      ((∀ η, L f η = 0) ↔
        ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A * η + B) / (1 + η ^ 2) ^ 2)) ∧
    ¬ (∀ η, L (fun η => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))) η = 0) := by
  refine ⟨part1, ?_⟩
  intro hL
  obtain ⟨A, B, h⟩ := (part1 f0 f0_contDiff).mp hL
  have k0 := h 0
  have k1 := h 1
  have k2 := h 2
  rw [f0_second] at k0 k1 k2
  have hc : 0 < 16 / Real.pi := by positivity
  norm_num at k0 k1 k2
  have e1 : A + B = -(16 / Real.pi) / 2 := by
    field_simp at k1 ⊢
    linarith
  have e2 : 2 * A + B = -(16 / Real.pi) * 2 / 5 := by
    field_simp at k2 ⊢
    linarith
  have e0 : B = 0 := by
    exact k0.symm
  rw [e0] at e1 e2
  linarith

end OMA.MO334363

theorem OMA.solution : type_of% @OMA.S_mo_334363.main := by
  exact OMA.MO334363.main'
