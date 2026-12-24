import OMAReductions.R_mo_440978_R1

namespace OMA.R_mo_440978_R1_H2_R1

open OMA.S_mo_440978 (IsHarmonic BoundedAboveOnPortion)

/-- Functions already bounded above on a `1 / 4`-portion of `Q N`. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
    ∀ u : ℤ × ℤ → ℝ, IsHarmonic u →
      (¬ ∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f n) →
      (¬ ∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f m) →
      BoundedAboveOnPortion (1 / 4) u →
      ¬ BoundedAboveOnPortion ε u

/-- Functions not bounded above on a `1 / 4`-portion of `Q N`. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
    ∀ u : ℤ × ℤ → ℝ, IsHarmonic u →
      (¬ ∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f n) →
      (¬ ∃ f : ℤ → ℝ, ∀ n m : ℤ, u (n, m) = f m) →
      ¬ BoundedAboveOnPortion (1 / 4) u →
      ¬ BoundedAboveOnPortion ε u

theorem main : H1 → H2 → OMA.R_mo_440978_R1.H2 := by
  intro h1 _
  exact h1 |> fun ⟨ε, hε, hle, hf⟩ => ⟨ε, hε, hle, fun u hu hx hy hbd => by
    have hq : BoundedAboveOnPortion (1 / 4) u := by
      obtain ⟨N0, hN0⟩ := hbd
      exact ⟨N0, fun N hN =>
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans (hN0 N hN)⟩
    exact hf u hu hx hy hq hbd⟩

end OMA.R_mo_440978_R1_H2_R1
