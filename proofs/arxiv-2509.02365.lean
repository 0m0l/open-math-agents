import OMAStatements.S_arxiv_2509_02365
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365.main := by
  intro U Q A cross act invAct φ
  have g : ∀ a b c d e : ℂˣ, (a * b * c * (c * d * e)⁻¹ = 1 ↔ a * b = d * e) := by
    intro a b c d e
    rw [mul_inv_eq_one, show c * d * e = d * e * c by ac_rfl]
    exact mul_left_inj c
  have h1 : ∀ p, φ p * (φ p)⁻¹ = 1 ∧ (φ p)⁻¹ * φ p = 1 :=
    fun p => ⟨mul_inv_cancel _, inv_mul_cancel _⟩
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨fun m => (g _ _ _ _ _).1 (h2 m), fun m => mul_inv_eq_one.1 (h3 m)⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h1, fun m => (g _ _ _ _ _).2 (h2 m), fun m => mul_inv_eq_one.2 (h3 m)⟩
