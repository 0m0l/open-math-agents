import Mathlib

/-!
# MathOverflow 473058: Chaotic dynamics of maps on unit square that are NOT Triangular

Source: https://mathoverflow.net/questions/473058
Credit: @YevhenDiachenko0

The title question: is there a continuous map `F : I² → I²` with chaotic properties that is
genuinely not a triangular map? The post lists the admissible chaotic properties ("any of the
following"); we use "having a horseshoe", with the post's definition: compact sets
`J_1, …, J_s` (here `s ≥ 2`) with nonempty interiors and pairwise disjoint interiors such that
`⋂ᵢ F(Jᵢ) ⊇ ⋃ᵢ Jᵢ`. The square is `I × I` with `I = unitInterval = [0,1]`; interiors are
taken in the square (the metric space `X` of the post). Triangular map: `G(x,y) = (f x, g(x,y))`
with `f : I → I`, `g : I × I → I` continuous. "Genuinely not triangular" in the post: there is no
compact set with nonempty interior on which `F` agrees with a triangular map and on which the
dynamics is chaotic; we state the stronger property with the chaos clause dropped (no compact set
with nonempty interior on which `F` agrees with any triangular map), which implies the post's.
-/

open unitInterval

namespace OMA.S_mo_473058

/-- Triangular maps of the unit square `I × I`: `G (x, y) = (f x, g (x, y))` with continuous
base map `f : I → I` and continuous fibre map `g : I × I → I`. -/
def IsTriangular (G : I × I → I × I) : Prop :=
  ∃ f : I → I, ∃ g : I × I → I, Continuous f ∧ Continuous g ∧ ∀ p, G p = (f p.1, g p)

/-- `F` has a horseshoe (definition of the post, with `s ≥ 2` pieces): compact sets
`J_1, …, J_s ⊆ I × I` with nonempty interiors and pairwise disjoint interiors such that
`⋂ᵢ F(Jᵢ) ⊇ ⋃ᵢ Jᵢ`. -/
def HasHorseshoe (F : I × I → I × I) : Prop :=
  ∃ s : ℕ, 2 ≤ s ∧ ∃ J : Fin s → Set (I × I),
    (∀ i, IsCompact (J i) ∧ (interior (J i)).Nonempty) ∧
    Pairwise (fun i j => Disjoint (interior (J i)) (interior (J j))) ∧
    (⋃ i, J i) ⊆ ⋂ i, F '' (J i)

/-- `F` is genuinely not triangular: there is no compact set with nonempty interior on which
`F` agrees with a triangular map of the square. -/
def GenuinelyNotTriangular (F : I × I → I × I) : Prop :=
  ¬ ∃ K : Set (I × I), IsCompact K ∧ (interior K).Nonempty ∧
    ∃ G : I × I → I × I, IsTriangular G ∧ Set.EqOn F G K

theorem main : ∃ F : I × I → I × I,
    Continuous F ∧ HasHorseshoe F ∧ GenuinelyNotTriangular F := by
  sorry

end OMA.S_mo_473058
