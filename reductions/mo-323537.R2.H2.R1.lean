import OMAReductions.R_mo_323537_R2

namespace OMA.R_mo_323537_R2_H2_R1

/-- Compact case (`CompactSpace X`). -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X],
    CompactSpace X → Nonempty X →
    (¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (X ≃ᵢ E)) →
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
      ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (a : E × X → X) (p : X → E) (C : Set X),
      UniformContinuous a ∧ UniformContinuous p ∧ IsCompact C ∧
      (∀ x : X, a (0, x) = x) ∧
      (∀ (u v : E) (x : X), a (u, a (v, x)) = a (u + v, x)) ∧
      (∀ (v : E) (x : X), p (a (v, x)) = v + p x) ∧
      (∀ x : X, ∃ (v : E) (y : X), y ∈ C ∧ a (v, y) = x)

/-- Noncompact case (`¬ CompactSpace X`). -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X],
    ¬ CompactSpace X → Nonempty X →
    (¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (X ≃ᵢ E)) →
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
      ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (a : E × X → X) (p : X → E) (C : Set X),
      UniformContinuous a ∧ UniformContinuous p ∧ IsCompact C ∧
      (∀ x : X, a (0, x) = x) ∧
      (∀ (u v : E) (x : X), a (u, a (v, x)) = a (u + v, x)) ∧
      (∀ (v : E) (x : X), p (a (v, x)) = v + p x) ∧
      (∀ x : X, ∃ (v : E) (y : X), y ∈ C ∧ a (v, y) = x)

theorem main : H1 → H2 → OMA.R_mo_323537_R2.H2 := by
  intro h1 h2 X _ _ hX hnorm htrans
  by_cases hc : CompactSpace X
  · exact h1 X hc hX hnorm htrans
  · exact h2 X hc hX hnorm htrans

end OMA.R_mo_323537_R2_H2_R1
