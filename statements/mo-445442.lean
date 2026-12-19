import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Recovering a smooth random function from a tempered distribution

Source: https://mathoverflow.net/questions/445442
Credit: @samuelkahessay

The question asks what the quoted concentration statement means across
two different Borel structures. We take the cited smoothness conclusion
as input and give a construction valid for *any* probability on the real
strong dual, independent of the covariance. No injection of all smooth
functions into the tempered distributions is available or needed.

F presents C∞(ℝⁿ) with its usual Polish topology. We use exactly two
properties of that topology, Polishness and continuity of integration
against smooth compactly supported tests. The latter only needs uniform
convergence on compact sets. The pairing on the other side is actual
strong-dual evaluation. A distribution is represented by a smooth
function if their pairings agree for every such test.

There is one Borel map on the entire strong dual recovering every smooth
representative wherever it exists. Thus every Borel event in F has a
Borel proxy in the dual on all regular samples. Under almost sure
regularity the resulting law on F is a probability uniquely determined
by countably many test coordinates jointly. No mollifier choice or
countability hypothesis on the Borel algebra of the dual is needed.

"Supported on" in the sense of concentration must be distinguished from
inclusion of the closed topological support. For a measure inner regular
on opens, we also characterize the latter by the existence of a *closed*
conull set of regular samples. We do not infer it from concentration.
-/

noncomputable section
namespace OMA.S_mo_445442
open Set MeasureTheory ContDiff

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Ambient (n : ℕ) := StrongDual ℝ (SchwartzMap (Space n) ℝ)
abbrev Smooth (n : ℕ) := {f : Space n → ℝ // ContDiff ℝ ∞ f}
abbrev Test (n : ℕ) := {f : Space n → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

variable {n : ℕ}

def observe (T : Ambient n) (φ : Test n) : ℝ :=
  T (φ.2.2.toSchwartzMap φ.2.1)

def pair (f : Smooth n) (φ : Test n) : ℝ :=
  ∫ x, φ.1 x * f.1 x

def represents (T : Ambient n) (f : Smooth n) : Prop :=
  ∀ φ, observe T φ = pair f φ

def regular (n : ℕ) := {T : Ambient n | ∃ f : Smooth n, represents T f}

theorem main :
    ∀ (n : ℕ) [MeasurableSpace (Ambient n)] [BorelSpace (Ambient n)]
    (F : Type*) [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (u : F ≃ Smooth n), (∀ φ, Continuous (fun f => pair (u f) φ)) →
    ∃ (r : Ambient n → F) (φ : ℕ → Test n), Measurable r ∧
      (∀ T f, represents T (u f) → r T = f) ∧
      (∀ A : Set F, MeasurableSet A → ∃ B : Set (Ambient n), MeasurableSet B ∧
        ∀ T f, represents T (u f) → (T ∈ B ↔ f ∈ A)) ∧
      ∀ μ : Measure (Ambient n), IsProbabilityMeasure μ →
        ((regular n ∈ ae μ) →
          IsProbabilityMeasure (μ.map r) ∧
          (∀ᵐ T ∂μ, represents T (u (r T))) ∧
          ∀ ν : Measure F,
            ν.map (fun f i => pair (u f) (φ i)) =
            μ.map (fun T i => observe T (φ i)) ↔ ν = μ.map r) ∧
        (μ.InnerRegularWRT IsCompact IsOpen →
          (μ.support ⊆ regular n ↔ ∃ C : Set (Ambient n),
            IsClosed C ∧ C ∈ ae μ ∧ C ⊆ regular n)) := by
  sorry

end OMA.S_mo_445442
