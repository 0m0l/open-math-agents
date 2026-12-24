import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Growth-track prediction, mean and classification without tangent coordinates

Source: user31017, https://mathoverflow.net/questions/121308 (CC BY-SA 3.0).
Credit: @NotAnonymous33

This is a methods question. We give an existence theorem with an explicit
distance-only rule and a uniform error certificate. X is the shape space
with the given geodesic distance, a the training starts and x the query.
T can be a compact time interval or just the sampled times. For P use
the observed growth tracks (evaluate the prediction at the desired time),
or, for prediction of a whole deformation starting at x, take
P i t = g_i(t) x, applying the fitted growth diffeomorphisms to x.
The second convention keeps the prediction in the given orbit and based
at x. The theorem works for *all* continuous tracks, including arbitrary
piecewise geodesics. No tangent representation or short-track assumption.

"Similar" in the question is qualitative. The certificate tests against
every possible true growth track y and every scale L simultaneously:
uniform discrepancy from y at most L times initial separation except for
f arbitrary outliers. Neither y, L, nor the bad indices are rule inputs.
An additive noise floor can be included by adding it to the weight.
The prediction is accurate at the scale of the (2f+1)st neighbor.
The mean is the sample-restricted Fréchet mean (squared-distance medoid).
Classify by nearest class prototype, e.g. the class means. We give a
margin certificate for when a predicted track gives the true class.
-/

namespace OMA.S_mo_121308

open Finset
noncomputable section
variable {n : ℕ} {T X : Type} [TopologicalSpace T] [CompactSpace T] [MetricSpace X]

def compatible (P : Fin n → C(T, X)) (w : Fin n → ℝ)
    (B : Finset (Fin n)) (L : ℝ) : Prop :=
  ∀ i ∉ B, ∀ j ∉ B, dist (P i) (P j) ≤ L * (w i + w j)

def select (P : Fin n → C(T, X)) (w : Fin n → ℝ) (f : ℕ)
    (B : Finset (Fin n)) (j : Fin n) (c : ℝ) : Prop :=
  B.card ≤ f ∧ j ∉ B ∧ (∀ i ∉ B, w j ≤ w i) ∧
  compatible P w B c ∧
  ∀ D : Finset (Fin n), D.card ≤ f → ∀ l : ℝ, compatible P w D l → c ≤ l

def energy (P : Fin n → C(T, X)) (p : C(T, X)) : ℝ :=
  ∑ i, dist p (P i) ^ 2

def classify (p : C(T, X)) (ε : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ Q : Fin k → C(T, X),
  ∃ a : Fin k, (∀ b, dist p (Q a) ≤ dist p (Q b)) ∧
    ((∀ b, b ≠ a → dist p (Q a) + 2 * ε < dist p (Q b)) →
      ∀ y : C(T, X), dist p y ≤ ε → ∀ b, b ≠ a → dist y (Q a) < dist y (Q b))

theorem main :
    ∀ {n f : ℕ}, 2 * f < n →
    ∀ {T X : Type} [TopologicalSpace T] [CompactSpace T] [MetricSpace X],
    ∀ (a : Fin n → X) (x : X), (∀ i, a i ≠ x) →
    ∀ b : ℝ, 0 ≤ b → ∀ P : Fin n → C(T, X),
    let w := fun i => dist (a i) x + b
    (∃ m, ∀ i, energy P (P m) ≤ energy P (P i)) ∧
    ∃ B j c, select P w f B j c ∧
      (∀ t₀, (∀ i, P i t₀ = x) → P j t₀ = x) ∧
      (∀ ε : ℝ, classify (P j) ε) ∧
      ∀ (y : C(T, X)) (L : ℝ), 0 ≤ L →
      ∀ D : Finset (Fin n), D.card ≤ f → (∀ i ∉ D, dist (P i) y ≤ L * w i) →
      c ≤ L ∧ ∀ R : ℝ, 2 * f < (univ.filter (fun i => w i ≤ R)).card →
        dist (P j) y ≤ c * (w j + R) + L * R ∧
        dist (P j) y ≤ 3 * L * R ∧ ∀ t, dist (P j t) (y t) ≤ 3 * L * R := by
  sorry

end
end OMA.S_mo_121308
