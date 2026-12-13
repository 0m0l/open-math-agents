import OMAStatements.S_mo_361580
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  have happ : ∀ (g : G) (f : X → H) (x : X),
      (OMA.S_mo_361580.onFunctions G X H g) f x = f (g⁻¹ • x) := fun _ _ _ => rfl
  constructor
  · intro hc
    have h1 : ∀ x, φ 1 x = 1 := by
      intro x
      have := hc 1 1 x
      simp only [mul_one, one_smul] at this
      exact (mul_eq_left.mp this.symm)
    refine ⟨{ toFun := fun g => ⟨fun y => φ g (g⁻¹ • y), g⟩,
              map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
    · ext y
      · simp [h1]
      · rfl
    · intro g k
      ext y
      · simp only [SemidirectProduct.mul_left, Pi.mul_apply, happ]
        rw [show (g * k)⁻¹ • y = k⁻¹ • g⁻¹ • y by rw [mul_inv_rev, mul_smul], hc]
        simp
      · rfl
    · intro g; rfl
    · intro g x; simp
  · rintro ⟨s, hs, hsx⟩ g k x
    rw [← hsx, ← hsx, ← hsx, map_mul, SemidirectProduct.mul_left, Pi.mul_apply, happ, hs,
      mul_smul, inv_smul_smul]
