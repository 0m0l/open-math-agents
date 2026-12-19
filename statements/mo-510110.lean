import Mathlib

/-!
# The absolute-to-relative map for a cup-and-cap tangle

Source: https://mathoverflow.net/questions/510110

This example answers the question about the extension supplied by the homotopy long
exact sequence. The tangle has one properly embedded arc with both endpoints on the
bottom boundary sphere and one with both endpoints on the top boundary sphere.
The middle sphere lies in the exterior, and the canonical map from the absolute
second homotopy group to the relative second homotopy classes is constant.

A relative class is represented by a square with three sides fixed at the basepoint
and its remaining side in the exterior, modulo homotopies with the same conditions.
-/

namespace TangleCube

abbrev I := unitInterval
abbrev Square := I × I

def FixedFaces (p : Square) : Prop :=
  p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1

/-- Maps representing absolute two-dimensional homotopy classes. -/
def Absolute {X : Type*} [TopologicalSpace X] (b : X) (f : C(Square, X)) : Prop :=
  ∀ p, FixedFaces p ∨ p.2 = 0 → f p = b

/-- The three fixed faces of a relative square have value b. Its free edge lies in A. -/
def Relative {X : Type*} [TopologicalSpace X] (A : Set X) (b : X)
    (f : C(Square, X)) : Prop :=
  (∀ p, FixedFaces p → f p = b) ∧ (∀ t : I, f (t, 0) ∈ A)

end TangleCube


namespace TangleCube

namespace Classes

variable {X : Type*} [TopologicalSpace X]

def relativeSetoid (A : Set X) (b : X) : Setoid {f : C(Square,X) // Relative A b f} where
  r f g := ContinuousMap.HomotopicWith f.1 g.1 (Relative A b)
  iseqv := ⟨fun f => .refl f.1 f.2, fun h => h.symm, fun h k => h.trans k⟩

abbrev RelativeClasses (A : Set X) (b : X) := Quotient (relativeSetoid A b)

private def squareCoords :
    {g : C(Square, Fin 2 → I) //
      ∀ p, FixedFaces p ∨ p.2 = 0 → g p ∈ Cube.boundary (Fin 2)} := by
  let g : C(Square, Fin 2 → I) := ⟨fun p => ![p.1, p.2], continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩
  refine ⟨g, ?_⟩
  intro p hp
  rcases hp with hp | hp
  · rcases hp with h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inr h⟩
  · exact ⟨1, Or.inl hp⟩

/-- Write the two coordinates of a Mathlib absolute square as an ordered pair. -/
def squareOfLoop {b : X} (f : GenLoop (Fin 2) X b) : {g : C(Square, X) // Absolute b g} :=
  ⟨f.val.comp squareCoords.val, fun p hp => f.property _ (squareCoords.property p hp)⟩

/-- The canonical map regards each absolute square as a relative square. -/
def canonical (A : Set X) (b : X) (hb : b ∈ A) :
    HomotopyGroup.Pi 2 X b → RelativeClasses A b := by
  have absolute_is_relative {f : C(Square, X)} (hf : Absolute b f) : Relative A b f := by
    refine ⟨fun p hp => hf p (Or.inl hp), ?_⟩
    intro t
    rw [hf (t, 0) (Or.inr rfl)]
    exact hb
  change Quotient (GenLoop.Homotopic.setoid (Fin 2) b) → RelativeClasses A b
  refine Quotient.map (fun f => ⟨(squareOfLoop f).val, absolute_is_relative (squareOfLoop f).property⟩) ?_
  intro f g h
  change GenLoop.Homotopic f g at h
  rcases h with ⟨H⟩
  refine ⟨{ toHomotopy := H.toHomotopy.compContinuousMap squareCoords.val, prop' := ?_ }⟩
  intro s
  apply absolute_is_relative
  intro p hp
  exact (H.prop' s _ (squareCoords.property p hp)).trans ((squareOfLoop f).property p hp)

def zeroClass (A : Set X) (b : X) (hb : b ∈ A) : RelativeClasses A b :=
  Quotient.mk _ ⟨ContinuousMap.const Square b, ⟨fun _ _ => rfl, fun _ => hb⟩⟩

end Classes
end TangleCube

namespace TangleTube

noncomputable section

open TangleCube

/-- The unit sphere in real three-space, with coordinates written as a nested pair. -/
abbrev Sphere := {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

abbrev X := I × Sphere

/-- The open normal disk of radius one sixteenth. -/
abbrev Disk := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 < (1/16 : ℝ) ^ 2}

def diskZero : Disk := ⟨(0, 0), by norm_num⟩

def half : I := ⟨1/2, by constructor <;> norm_num⟩

/-- Reflection of the interval across its midpoint. -/
def flip (t : I) : I :=
  ⟨1 - (t : ℝ), ⟨sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩⟩

def radius (t x : ℝ) : ℝ := Real.sqrt (t ^ 2 + x ^ 2)

/-- An open tube about the bottom semicircle in the northern hemisphere chart. -/
def tube0 : Set X :=
  {p | 0 < p.2.val.2.2 ∧
    (radius p.1 p.2.val.1 - 1/8) ^ 2 + p.2.val.2.1 ^ 2 < (1/16 : ℝ) ^ 2}

/-- The reflected tube about the top semicircle. -/
def tube1 : Set X := (fun p : X => (flip p.1, p.2)) ⁻¹' tube0

end

end TangleTube

namespace OMA.S_mo_510110

open TangleTube TangleCube TangleCube.Classes

theorem main :
    IsOpen tube0 ∧ IsOpen tube1 ∧ Disjoint tube0 tube1 ∧
    (∀ p ∈ tube0, (p.1 : ℝ) < 1/4) ∧ (∀ p ∈ tube1, 3/4 < (p.1 : ℝ)) ∧
    (∃ (chart0 : I × Disk ≃ₜ tube0) (chart1 : I × Disk ≃ₜ tube1),
      Topology.IsClosedEmbedding (fun u : I => (chart0 (u, diskZero)).val) ∧
      Topology.IsClosedEmbedding (fun u : I => (chart1 (u, diskZero)).val) ∧
      (∀ u d, (chart0 (u, d)).val.1 = 0 ↔ u = 0 ∨ u = 1) ∧
      (∀ u d, (chart1 (u, d)).val.1 = 1 ↔ u = 0 ∨ u = 1)) ∧
    (∀ b : Sphere, (half, b) ∈ (tube0 ∪ tube1)ᶜ) ∧
    (∀ (b : Sphere) (hb : (half, b) ∈ (tube0 ∪ tube1)ᶜ),
      (∀ c, canonical (tube0 ∪ tube1)ᶜ (half, b) hb c =
        zeroClass (tube0 ∪ tube1)ᶜ (half, b) hb) ∧
      (∀ fromInt : ℤ → HomotopyGroup.Pi 2 X (half, b),
        ¬ Function.Injective
          (canonical (tube0 ∪ tube1)ᶜ (half, b) hb ∘ fromInt))) := by
  sorry

end OMA.S_mo_510110
