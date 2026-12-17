import Mathlib

/-!
# Observability inequality for the heat equation

Source: https://mathoverflow.net/questions/302814
Credit: @bufoproover

Consider the backward heat equation ∂ₜφ + Δφ = 0 in Ω × (0,T), with
φ = 0 on ∂Ω × (0,T) and φ(x,T) = φ_T(x) for x in Ω. For internal
observation on ω, write I(a,b) = ∫_ω ∫_a^b φ(x,t) dt dx. The three
inequalities in the question are

* ‖φ(·,0)‖² ≤ c I(0,T),
* ‖φ(·,T)‖² ≤ c I(0,T),
* I(T/4,3T/4) ≤ c I(0,T).

Are these equivalent? The question suggests the change of variables
s = T − t for the first two and asks how the third, associated with
a global Carleman estimate, is related to them.

The spatial dimension is a positive integer, Ω is an open connected
domain, ω is a nonempty open subset of Ω, and T is positive. No
boundedness or strict inclusion is imposed. Solutions are real-valued
and classical: continuous on the closed cylinder, continuously
differentiable in its interior, and twice continuously differentiable
in space at each interior time. The two endpoint slices are square
integrable on Ω, and φ is integrable on ω × [0,T]. The endpoint norms
are L² norms on Ω. All integrals are Lebesgue integrals, with the
observation integrands signed as printed.

For fixed Ω, ω and T, an estimate means that a positive constant c
works for every terminal datum and every admissible solution with
that datum. The constants may differ between estimates. The
statement is that the three estimates are not equivalent in general.
-/

namespace OMA.S_mo_302814

open Set MeasureTheory InnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def BackwardSolution {n : ℕ} (Ω ω : Set (Space n)) (T : ℝ)
    (φT : Space n → ℝ) (φ : Space n → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) (closure Ω ×ˢ Icc 0 T) ∧
  ContDiffOn ℝ 1 (Function.uncurry φ) (Ω ×ˢ Ioo 0 T) ∧
  (∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (fun x => φ x t) Ω) ∧
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T,
    deriv (φ x) t + Laplacian.laplacian (fun y => φ y t) x = 0) ∧
  (∀ x ∈ frontier Ω, ∀ t ∈ Ioo 0 T, φ x t = 0) ∧
  (∀ x ∈ Ω, φ x T = φT x) ∧
  IntegrableOn (fun x => (φ x 0) ^ 2) Ω ∧
  IntegrableOn (fun x => (φ x T) ^ 2) Ω ∧
  IntegrableOn (Function.uncurry φ) (ω ×ˢ Icc 0 T)
    ((volume : Measure (Space n)).prod (volume : Measure ℝ))

noncomputable def observation {n : ℕ} (ω : Set (Space n))
    (φ : Space n → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in ω, (∫ t in a..b, φ x t)

def HasEstimate {n : ℕ} (Ω ω : Set (Space n)) (T : ℝ)
    (lhs : (Space n → ℝ → ℝ) → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (φT : Space n → ℝ) (φ : Space n → ℝ → ℝ),
      BackwardSolution Ω ω T φT φ →
        lhs φ ≤ c * observation ω φ 0 T

theorem main :
    ¬ (∀ (n : ℕ) (Ω ω : Set (Space n)) (T : ℝ),
      0 < n → IsOpen Ω → IsConnected Ω → IsOpen ω → ω.Nonempty →
      ω ⊆ Ω → 0 < T →
      let first := HasEstimate Ω ω T (fun φ => ∫ x in Ω, (φ x 0) ^ 2)
      let second := HasEstimate Ω ω T (fun φ => ∫ x in Ω, (φ x T) ^ 2)
      let third := HasEstimate Ω ω T (fun φ => observation ω φ (T / 4) (3 * T / 4))
      (first ↔ second) ∧ (second ↔ third)) := by
  sorry

end OMA.S_mo_302814
