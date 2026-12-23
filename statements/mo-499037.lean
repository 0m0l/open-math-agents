import Mathlib

/-!
# Probability mass control of Bellman-Harris branching processes

Source: https://mathoverflow.net/questions/499037
Credit: @kent234535

Setup of the source. A Bellman-Harris (age-dependent) branching process starts with a
single particle at time `0`. Each particle waits a random time with distribution `G` (which
has a density on `(0, ∞)`), and then gives birth to a random number of children with
distribution `L`, each of which independently behaves the same way (particles do not die).
`Z(t)` denotes the number of particles born before time `t` (taking values in `ℕ∞` to allow
possible explosion).

Given a sequence of such processes `(G, L n)`, the question asks whether
`limsup_{n → ∞} P(L n > j) → 0` as `j → ∞` implies that for every fixed `T > 0`,
`limsup_{n → ∞} P(Z_n(T) > j) → 0` as `j → ∞`.

Formalization notes.
* Potential particles are indexed by the Ulam-Harris tree `List ℕ`, in reverse path order
  (`k :: u` is the `k`-th child of `u`, with `[]` the root particle at time `0`).
* `treeMeasure G L` is the infinite product probability measure assigning i.i.d. pairs
  `(waitTime, numChildren)` with law `G × L` to every node `u : List ℕ`.
* `HasDensityOnPos G` states that `G` is absolutely continuous with respect to Lebesgue
  measure with a density vanishing on `(-∞, 0]`.
-/

namespace OMA.S_mo_499037

open MeasureTheory
open scoped ENNReal

/-- A probability measure `G` on `ℝ` has a density on `(0, ∞)` if it is `volume.withDensity g`
for a measurable density `g : ℝ → ℝ≥0∞` vanishing on `(-∞, 0]`. -/
def HasDensityOnPos (G : Measure ℝ) : Prop :=
  ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ x ≤ 0, g x = 0) ∧ G = volume.withDensity g

/-- The infinite product probability measure on Ulam-Harris tree realizations `(ω u).1` (waiting
time) and `(ω u).2` (number of children), where each node independently has law `G × L`. -/
noncomputable def treeMeasure (G : Measure ℝ) [IsProbabilityMeasure G] (L : PMF ℕ) :
    Measure (List ℕ → ℝ × ℕ) :=
  Measure.infinitePi (fun _ : List ℕ => G.prod L.toMeasure)

/-- The birth time of potential particle `u` (in reverse path order, `k :: u` is the `k`-th
child of `u`). The root `[]` is born at `0`. -/
def birthTime (ω : List ℕ → ℝ × ℕ) : List ℕ → ℝ
  | [] => 0
  | _ :: u => birthTime ω u + (ω u).1

/-- Whether potential particle `u` is actually born in realization `ω`. -/
def isBorn (ω : List ℕ → ℝ × ℕ) : List ℕ → Prop
  | [] => True
  | k :: u => isBorn ω u ∧ k < (ω u).2

/-- The tail probability `P(L > j)`. -/
noncomputable def tailProbL (L : PMF ℕ) (j : ℕ) : ℝ :=
  (L.toMeasure (Set.Ioi j)).toReal

/-- The tail probability `P(Z(T) > j)`, where `Z(T)` is the number (in `ℕ∞`) of particles born
strictly before time `T`. -/
noncomputable def tailProbZ (G : Measure ℝ) [IsProbabilityMeasure G] (L : PMF ℕ) (T : ℝ)
    (j : ℕ) : ℝ :=
  (treeMeasure G L {ω | (j : ℕ∞) < ({u : List ℕ | isBorn ω u ∧ birthTime ω u < T}).encard}).toReal

/-- Conjectured tightness of `Z_n(T)` from tightness of `L_n` without moment bounds. -/
theorem main :
    ∀ (G : Measure ℝ) [IsProbabilityMeasure G],
      HasDensityOnPos G →
      ∀ (L : ℕ → PMF ℕ),
        Filter.Tendsto
          (fun j : ℕ => Filter.limsup (fun n : ℕ => tailProbL (L n) j) Filter.atTop)
          Filter.atTop (nhds 0) →
        ∀ T : ℝ, 0 < T →
          Filter.Tendsto
            (fun j : ℕ => Filter.limsup (fun n : ℕ => tailProbZ G (L n) T j) Filter.atTop)
            Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_499037
