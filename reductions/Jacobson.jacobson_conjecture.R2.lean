import FormalConjectures.Wikipedia.Jacobson
import Mathlib.RingTheory.Artinian.Ring

namespace OMA.R_Jacobson_jacobson_conjecture_R2

-- Credit: @bigdegenenergy

/-- The left Artinian case, with no commutativity assumption. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsRightNoetherianRing R]
    [IsArtinianRing R], (⨅ n : ℕ, Ring.jacobson R ^ n) = (0 : Ideal R)

/-- The remaining case: the radical powers separate each nonzero element
in a left and right Noetherian ring that is not left Artinian. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsRightNoetherianRing R],
    ¬ IsArtinianRing R → ∀ x : R, x ≠ 0 → ∃ n : ℕ, x ∉ Ring.jacobson R ^ n

theorem artinian_case : H1 := by
  intro R _ _ _ _
  have hnil : IsNilpotent (Ring.jacobson R) := by
    simpa only [Ideal.jacobson_bot] using
      (IsArtinianRing.isNilpotent_jacobson_bot (R := R))
  obtain ⟨n, hn⟩ := hnil
  apply le_antisymm
  · simpa only [hn] using (iInf_le (fun k : ℕ => Ring.jacobson R ^ k) n)
  · exact bot_le

theorem main : H1 → H2 → type_of% @Jacobson.jacobson_conjecture := by
  classical
  intro h₁ h₂ R _ _ _
  change (⨅ n : ℕ, Ring.jacobson R ^ n) = (0 : Ideal R)
  by_cases hA : IsArtinianRing R
  · letI : IsArtinianRing R := hA
    exact h₁ R
  · apply le_antisymm
    · intro x hx
      by_contra hx₀
      have hne : x ≠ 0 := fun he => hx₀ (he.symm ▸ (Ideal.zero_mem (0 : Ideal R)))
      obtain ⟨n, hn⟩ := h₂ R hA x hne
      exact hn (iInf_le (fun k : ℕ => Ring.jacobson R ^ k) n hx)
    · exact bot_le

end OMA.R_Jacobson_jacobson_conjecture_R2
