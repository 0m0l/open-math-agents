import Mathlib

/-!
Square-lattice phase dynamics from the source. Increasing angle measures
clockwise turns, with phases represented by their representatives in
[0,1). A cell copies the nearest different clockwise phase among its
eight neighbors and keeps its phase when all of them agree with it,
as specified by the author in the comments.

A cell stays at a specified color for T updates exactly when its
initial square of radius T has that color. On a nonconstant lattice
every cell changes infinitely often. For independent atomless phases
with full support, the reported local expansion and absorption both
occur with positive probability already in one step: a specified
cell's phase can gain two distinct copies or disappear everywhere.

Source: https://mathoverflow.net/questions/61643
Credit: @dzako.
-/

namespace OMA.S_mo_61643

open MeasureTheory Filter

noncomputable section

abbrev Cell := ℤ × ℤ
abbrev Color := Set.Ico (0:ℝ) 1
abbrev State := Cell → Color

def square (p : Cell) (n : ℕ) : Finset Cell :=
  Finset.Icc (p.1-n,p.2-n) (p.1+n,p.2+n)

def distanceCW (a b : Color) : ℝ :=
  if a < b then (b:ℝ)-a else 1+b-a

def options (s : State) (p : Cell) := (square p 1).filter (fun q ↦ s q ≠ s p)

def step (s : State) (p : Cell) : Color :=
  if h : (options s p).Nonempty then
    s (Classical.choose ((options s p).exists_min_image (fun q ↦ distanceCW (s p) (s q)) h))
  else s p

def run (s : State) (t : ℕ) : State := step^[t] s
def law (μ : Measure Color) [IsProbabilityMeasure μ] : Measure State :=
  Measure.infinitePi (fun _ : Cell ↦ μ)

theorem main :
    (∀ (s : State) (p : Cell) (a : Color) (T : ℕ),
      (∀ t ≤ T, run s t p = a) ↔ ∀ q ∈ square p T, s q = a) ∧
    (∀ s : State, (∃ p q, s p ≠ s q) →
      ∀ p : Cell, ∃ᶠ t : ℕ in atTop, run s (t+1) p ≠ run s t p) ∧
    (∀ (μ : Measure Color) [IsProbabilityMeasure μ] (p : Cell) (a : Color) (T : ℕ),
      law μ {s | ∀ t ≤ T, run s t p = a} = (μ {a})^((2*T+1)^2)) ∧
    (∀ (μ : Measure Color) [IsProbabilityMeasure μ] [NullSingletonClass μ] [μ.IsOpenPosMeasure],
      (∀ᵐ s ∂law μ, ∀ p : Cell, ∃ᶠ t : ℕ in atTop, run s (t+1) p ≠ run s t p) ∧
      0 < law μ {s | ∃ p q : Cell, p ≠ q ∧ step s p = s (0,0) ∧ step s q = s (0,0)} ∧
      0 < law μ {s | ∀ p : Cell, step s p ≠ s (0,0)}) := by
  sorry

end

end OMA.S_mo_61643
