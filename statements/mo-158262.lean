import Mathlib

open Set MeasureTheory ProbabilityTheory

universe u

namespace OMA.S_mo_158262

/-- Continuous paths through the identity at time zero, with the compact-open topology. -/
abbrev Path (G : Type*) [TopologicalSpace G] [One G] :=
  {ω : C(ℝ, G) // ω 0 = 1}

noncomputable instance {G : Type*} [TopologicalSpace G] [One G] :
    MeasurableSpace (Path G) := borel _

instance {G : Type*} [TopologicalSpace G] [One G] : BorelSpace (Path G) := ⟨rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The diagonal shift, recentered by right multiplication by the inverse of the value at time t. -/
def shift (t : ℝ) (ω : Path G) : Path G :=
  ⟨⟨fun s => ω.val (s + t) * (ω.val t)⁻¹,
      (ω.val.continuous.comp (continuous_id.add continuous_const)).mul continuous_const⟩,
    by simp⟩

/-- Paths whose forward shifts meet a set at arbitrarily large real times. -/
def visits (A : Set (Path G)) : Set (Path G) :=
  {ω | ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ shift t ω ∈ A}

/-- Ergodicity of the probability-preserving forward diagonal shifts. -/
structure ErgodicShifts (μ : Measure (Path G)) : Prop where
  preserving (t : ℝ) (ht : 0 ≤ t) : MeasurePreserving (shift t) μ μ
  trivial (B : Set (Path G)) (hB : MeasurableSet B)
      (hInv : ∀ t : ℝ, 0 ≤ t → shift t ⁻¹' B = B) : μ B = 0 ∨ μ Bᶜ = 0

def HasPositive (μ : Measure (Path G)) : Prop :=
  ∃ A : Set (Path G), MeasurableSet A ∧ μ A = 0 ∧ μ (visits A) ≠ 0

def HasFull (μ : Measure (Path G)) : Prop :=
  ∃ A : Set (Path G), MeasurableSet A ∧ μ A = 0 ∧ μ (visits A)ᶜ = 0

def HasAll (μ : Measure (Path G)) : Prop :=
  ∃ A : Set (Path G), MeasurableSet A ∧ μ A = 0 ∧ visits A = univ

/--
For a Polish group and an ergodic shift-invariant law, each of the three
visitation properties is equivalent to the law not being concentrated on one
path. In particular, the whole-space conclusion holds for the Wiener law in
the question. Only its forward Brownian marginal is needed for this specialization.
-/
theorem main :
    (∀ (G : Type u) [MetricSpace G] [CompleteSpace G] [SecondCountableTopology G]
        [Group G] [IsTopologicalGroup G] (μ : Measure (Path G)) [IsProbabilityMeasure μ],
        ErgodicShifts μ →
        ((HasPositive μ ↔ ∀ ω, μ {ω} ≠ 1) ∧
          (HasFull μ ↔ ∀ ω, μ {ω} ≠ 1) ∧ (HasAll μ ↔ ∀ ω, μ {ω} ≠ 1))) ∧
      (∀ (μ : Measure (Path (Multiplicative ℝ))) [IsProbabilityMeasure μ],
        ErgodicShifts μ →
        IsPreBrownianReal (fun t ω => Multiplicative.toAdd (ω.val (t : ℝ))) μ →
        HasAll μ) := by
  sorry

end OMA.S_mo_158262
