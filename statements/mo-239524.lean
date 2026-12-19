import Mathlib
/-! # Limits of definable maps
https://mathoverflow.net/questions/239524 -/
namespace OMA.S_mo_239524
open Set Filter Topology
/-- Closure operations on definable relations (in particular those of any expansion of the ordered real field). -/
structure Relations where
  D : {ι : Type} → [Finite ι] → Set (ι → ℝ) → Prop
  ltRel : ∀ {ι : Type} [Finite ι] (i j : ι), D {v | v i < v j}
  pull : ∀ {ι κ : Type} [Finite ι] [Finite κ] (p : ι → κ) {s}, D s → D {v | (v ∘ p) ∈ s}
  conj : ∀ {ι : Type} [Finite ι] {s t : Set (ι → ℝ)}, D s → D t → D (s ∩ t)
  neg : ∀ {ι : Type} [Finite ι] {s : Set (ι → ℝ)}, D s → D sᶜ
  ex : ∀ {ι : Type} [Finite ι] {s : Set (Option ι → ℝ)}, D s → D {v | ∃ r, Option.elim' r v ∈ s}

abbrev Cube (d : ℕ) := {x : Fin d → ℝ // ∀ i, x i ∈ Ioo 0 1}
def familyGraph {d} (F : ℝ → Cube d → ℝ) : Set (Option (Option (Fin d)) → ℝ) :=
  {v | ∃ h, F (v none) ⟨fun i => v (some (some i)), h⟩ = v (some none)}
def graph {d} (f : Cube d → ℝ) : Set (Option (Fin d) → ℝ) :=
  {v | ∃ h, f ⟨v ∘ some, h⟩ = v none}

theorem main : ∀ (R : Relations) (d : ℕ), 0 < d → ∀ (F : ℝ → Cube d → ℝ) (f : Cube d → ℝ),
    R.D (familyGraph F) → (∀ t x, F t x ∈ Ioo 0 1) → (∀ t, Continuous (F t)) →
    TendstoUniformly F f atTop → Continuous f ∧ R.D (graph f) := by sorry
end OMA.S_mo_239524
