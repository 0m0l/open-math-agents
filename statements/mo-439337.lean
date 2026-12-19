import Mathlib

open scoped RealInnerProductSpace

namespace OMA.S_mo_439337

abbrev E := EuclideanSpace ℝ (Fin 3)

def solidTube (γ γ' : ℝ → E) (c : ℝ) : Set E :=
  {p | ∃ t : ℝ, dist p (γ t) ≤ c ∧ inner ℝ (p - γ t) (γ' t) = 0}

def distanceTube (γ : ℝ → E) (c : ℝ) : Set E :=
  {p | ∃ t : ℝ, dist p (γ t) ≤ c}

theorem main : ∀ (γ γ' : ℝ → E) (c : ℝ), 0 < c → Function.Periodic γ 1 → (∀ t : ℝ, HasDerivAt γ (γ' t) t) → solidTube γ γ' c = distanceTube γ c := by sorry

end OMA.S_mo_439337
