import Mathlib

/-!
# A continuous-time random walk in an expanding lattice interval

Source: https://mathoverflow.net/questions/479412
Credit: @romechenko

The walk has total jump rate one. The exact finite-time survival law
uses ordered Poisson arrival times and counts the allowed step words.
A visit to either boundary ends survival. Lower and upper boundaries may expand independently. For a symmetric
power boundary, survival forever has positive probability exactly
above exponent one half.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_479412

abbrev Trajectory := (ℕ → ℝ) × (ℕ → Bool)

noncomputable def stepLaw : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

noncomputable def walkLaw : Measure Trajectory :=
  (Measure.infinitePi fun _ : ℕ => expMeasure 1).prod
    (Measure.infinitePi fun _ : ℕ => stepLaw)

def arrival (ω : Trajectory) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ω.1 i

def site (z : ℤ) (ω : Trajectory) (k : ℕ) : ℤ :=
  z + ∑ i ∈ Finset.range k, if ω.2 i then 1 else -1

def Survives (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ) (ω : Trajectory) : Prop :=
  ∀ k, arrival ω k ≤ t →
    lower (arrival ω k) < (site z ω k : ℝ) ∧ (site z ω k : ℝ) < upper (arrival ω k)

def orderedArrivals (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {a | StrictMono a ∧ ∀ i, 0 < a i ∧ a i ≤ t}

def wordSite {k : ℕ} (z : ℤ) (b : Fin k → Bool) (i : Fin k) : ℤ :=
  z + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ i), if b j then 1 else -1

noncomputable def legalCount (lower upper : ℝ → ℝ) (z : ℤ) {k : ℕ}
    (a : Fin k → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun b : Fin k → Bool =>
    lower 0 < (z : ℝ) ∧ (z : ℝ) < upper 0 ∧
    ∀ i, lower (a i) < (wordSite z b i : ℝ) ∧
      (wordSite z b i : ℝ) < upper (a i)).card

noncomputable def radius (c α t : ℝ) : ℝ :=
  c * (1 + max t 0) ^ α

theorem main :
    (∀ (lower upper : ℝ → ℝ) (z : ℤ) (t : ℝ),
      Antitone lower → Monotone upper → 0 ≤ t →
      (walkLaw {ω | Survives lower upper z t ω}).toReal =
        Real.exp (-t) * ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k *
          ∫ a in orderedArrivals k t, (legalCount lower upper z a : ℝ)) ∧
    (∀ c α : ℝ, 0 < c → 0 < α →
      (0 < walkLaw {ω | ∀ k, |(site 0 ω k : ℝ)| < radius c α (arrival ω k)} ↔
        (1 / 2 : ℝ) < α)) := by
  sorry

end OMA.S_mo_479412
