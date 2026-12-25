import OMAStatements.S_mo_486271
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486271.main := by
  intro A B D R S Q C _ _ _ _ _ _ _ u v i j det mean f hj hdet hmean hcont hrat hzero hne
  have first : ∃ a b r, f (a * (a⁻¹ * u r * a)) b ≠ f a b := by
    by_contra hcon
    push_neg at hcon
    have hu : ∀ r a b, f (u r * a) b = f a b := by
      intro r a b
      have := hcon a b r
      simpa [mul_assoc] using this
    have hv : ∀ a b s, f a (v s * b) = f a b := by
      intro a b
      have h := hj.equalizer (hcont a b) (continuous_const (y := f a b)) (by
        funext q
        simp only [Function.comp]
        have := hrat q a b
        rwa [hu] at this)
      intro s
      exact congrFun h s
    obtain ⟨a, b, hab⟩ := hne
    apply hab
    have := hzero a b
    simp only [hu, hv] at this
    rwa [hmean] at this
  refine ⟨first, ?_⟩
  intro hall
  obtain ⟨a, b, r, h⟩ := first
  apply h
  apply hall
  simp [hdet]
