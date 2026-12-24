import Mathlib

noncomputable section
open Finset MeasureTheory
namespace OMA.S_mo_165477
abbrev I := Set.Icc (0 : ℝ) 1
abbrev Dist (n : ℕ) := {q : Fin n → ℝ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}
abbrev Obs (n m : ℕ) := Fin m → Fin n
variable {n m : ℕ}
def mass (q : Dist n) (x : Obs n m) : ℝ := ∏ i, q.val (x i)
def tv (p q : Dist n) : ℝ := (∑ i, |p.val i - q.val i|) / 2
def hit (p q : Dist n) (e : ℝ) : Set I := {z | |z.val - tv p q| ≤ e}

/-- Randomized estimates conditional on ordered iid observations. -/
def sufficient (p : Dist n) (e : ℝ) (m : ℕ) : Prop :=
  ∃ μ : Obs n m → ProbabilityMeasure I, ∀ q : Dist n,
    (2:ℝ)/3 ≤ ∑ x, mass q x * (μ x : Measure I).real (hit p q e)

/-- Maximum weight in a radius-e window of the likelihood-weighted TV values. -/
def peak (p : Dist n) (e : ℝ) (s : Finset (Dist n)) (w : s → ℝ) (x : Obs n m) :=
  sSup (Set.range fun z : I =>
    ∑ q : s, (w q * mass q.val x) * (hit p q.val e).indicator (fun _ => (1:ℝ)) z)

def passes (p : Dist n) (e : ℝ) (m : ℕ) : Prop :=
  ∀ (s : Finset (Dist n)) (w : s → ℝ), (∀ q, 0 ≤ w q) →
    (∑ q, w q * ((2:ℝ)/3)) ≤ ∑ x : Obs n m, peak p e s w x


theorem main : ∀ {n : ℕ} (p : Dist n) (e : ℝ), 0 < e →
    (∀ m : ℕ, sufficient p e m ↔ passes p e m) ∧
    (∀ m : ℕ, 0 < m → 3 * (n : ℝ) ≤ 4 * (m : ℝ) * e^2 → sufficient p e m) ∧
    (∀ m : ℕ, sufficient p e m ↔ sInf {k | passes p e k} ≤ m) := by sorry

end OMA.S_mo_165477
