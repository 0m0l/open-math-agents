import Mathlib

namespace OMA.S_mo_461106

noncomputable def closedPolydisc (n : ℕ) : Set (Fin n → ℂ) :=
  {z | ∀ i, ‖z i‖ ≤ 1}

noncomputable def torus (n : ℕ) : Set (Fin n → ℂ) :=
  {z | ∀ i, ‖z i‖ = 1}

noncomputable def HolomorphicOnInterior (n : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  ContinuousOn f (closedPolydisc n) ∧
  DifferentiableOn ℂ f (interior (closedPolydisc n))

noncomputable def A (n : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {f | HolomorphicOnInterior n f}

noncomputable def IsBoundary (n : ℕ) (E : Set (Fin n → ℂ)) : Prop :=
  E ⊆ closedPolydisc n ∧
  ∀ f : (Fin n → ℂ) → ℂ, f ∈ A n →
    ∀ z ∈ closedPolydisc n,
      ‖f z‖ ≤ sSup ((fun w : Fin n → ℂ => ‖f w‖) '' E)

noncomputable def ShilovBoundary (n : ℕ) : Set (Fin n → ℂ) :=
  Set.sInter {E : Set (Fin n → ℂ) | IsClosed E ∧ IsBoundary n E}

theorem main : ∀ n : ℕ, ShilovBoundary n = torus n := by
  sorry

end OMA.S_mo_461106
