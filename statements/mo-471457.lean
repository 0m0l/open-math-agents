import Mathlib

/-!
# Order and path topologies on a time-oriented Lorentzian manifold

Source: https://mathoverflow.net/questions/471457

This states a counterexample to the main question about the given map.
The spacetime is the flat null cylinder with coordinates t and x mod 1,
metric `-2 dt dx`, and time orientation `(1, 1)`. The quotient charts
measure the local chronological relation using the Lorentz metric.
The path topology tests openness on the images of continuous timelike
paths, with their manifold subspace topology. The question of another
map between the same path spaces is outside this statement.
-/

open Set Filter Topology

namespace OMA.S_mo_471457

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev Circle := AddCircle (1 : ℝ)
abbrev Cylinder := ℝ × Circle

noncomputable def circleChart (a : ℝ) : OpenPartialHomeomorph Circle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

noncomputable def cylinderChart (a : ℝ) : OpenPartialHomeomorph Cylinder (ℝ × ℝ) :=
  (OpenPartialHomeomorph.refl ℝ).prod (circleChart a)

def lorentz (u v : ℝ × ℝ) : ℝ := -u.1 * v.2 - u.2 * v.1

def futureVector (u : ℝ × ℝ) : Prop := lorentz u u < 0 ∧ lorentz u (1, 1) < 0

/-- The local chronology in an actual Lorentz coordinate chart, using
coordinate paths with future timelike derivatives. -/
def chartChronology (a : ℝ) (p q : Cylinder) : Prop :=
  ∃ c : ℝ → ℝ × ℝ, ContinuousOn c (Icc 0 1) ∧
    c 0 = cylinderChart a p ∧ c 1 = cylinderChart a q ∧
    MapsTo c (Icc 0 1) (cylinderChart a).target ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ w : ℝ × ℝ,
      HasDerivWithinAt c w (Ioo (0 : ℝ) 1) t ∧ futureVector w

/-- The local chronological comparisons use the Lorentz metric in actual
quotient charts. The Boolean fixes the time orientation along the path. -/
def chartOriented {I : Set ℝ} (future : Bool) (γ : I → Cylinder) : Prop :=
  Continuous γ ∧ ∀ t : I, ∃ a : ℝ, γ t ∈ (cylinderChart a).source ∧
    ∀ᶠ u in 𝓝 t, γ u ∈ (cylinderChart a).source ∧
      (t < u → if future then chartChronology a (γ t) (γ u) else chartChronology a (γ u) (γ t)) ∧
      (u < t → if future then chartChronology a (γ u) (γ t) else chartChronology a (γ t) (γ u))

def chartPathChronology (p q : Cylinder) : Prop :=
  ∃ γ : unitInterval → Cylinder, chartOriented true γ ∧ γ 0 = p ∧ γ 1 = q

def chartPathOpen (U : Set Cylinder) : Prop :=
  ∀ (I : Set ℝ), I.OrdConnected → ∀ γ : I → Cylinder,
    (chartOriented true γ ∨ chartOriented false γ) →
    IsOpen ((Subtype.val : range γ → Cylinder) ⁻¹' U)

def chartPathTopology : TopologicalSpace Cylinder where
  IsOpen := chartPathOpen
  isOpen_univ := by intro I _ γ _; simp
  isOpen_inter := by
    intro U V hU hV I hI γ hγ
    rw [preimage_inter]
    exact (hU I hI γ hγ).inter (hV I hI γ hγ)
  isOpen_sUnion := by
    intro S hS I hI γ hγ
    have hEq : (Subtype.val : range γ → Cylinder) ⁻¹' ⋃₀ S =
        ⋃ U : S, (Subtype.val : range γ → Cylinder) ⁻¹' (U : Set Cylinder) := by
      ext p
      simp
    rw [hEq]
    exact isOpen_iUnion (fun U : S => hS U U.property I hI γ hγ)

/-- A chronology-preserving manifold homeomorphism need not preserve the
path topology, even on a connected time-oriented null cylinder. -/
theorem main : ∃ φ : Cylinder ≃ₜ Cylinder,
    (∀ p q, chartPathChronology p q ↔ chartPathChronology (φ p) (φ q)) ∧
    ¬ @Continuous Cylinder Cylinder chartPathTopology chartPathTopology φ := by
  sorry

end OMA.S_mo_471457
