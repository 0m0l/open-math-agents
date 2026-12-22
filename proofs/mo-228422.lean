import OMAStatements.S_mo_228422
import Mathlib

private lemma twist (x y : Circle) (a b : ℤˣ) :
    (x ^ (b : ℤ) * y ^ (a : ℤ)) ^ ((a*b : ℤˣ) : ℤ) = x ^ (a : ℤ) * y ^ (b : ℤ) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;> simp [mul_comm]

private lemma twice (x : Circle) (a : ℤˣ) : (x ^ (a : ℤ)) ^ (a : ℤ) = x := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  constructor
  · rintro ⟨h1, _, hm⟩
    let ρ : G →* Circle := {
      toFun := fun g => χ g ^ (α g : ℤ)
      map_one' := by simp [h1]
      map_mul' := by intro g h; rw [hm, map_mul]; exact twist _ _ _ _ }
    refine ⟨ρ, fun g => (twice _ _).symm, ?_⟩
    intro σ hσ
    apply MonoidHom.ext
    intro g
    change σ g = χ g ^ (α g : ℤ)
    rw [hσ g, twice]
  · rintro ⟨ρ, hp, _⟩
    refine ⟨by simp [hp], ?_, ?_⟩
    · intro g h
      simp [hp, map_mul, mul_comm]
    · intro g h
      simp only [hp, map_mul, Units.val_mul, mul_zpow, ← zpow_mul]
      rw [mul_comm (α h : ℤ) (α g : ℤ)]
