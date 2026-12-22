import Mathlib

/-!
# Possible Birkhoff spectra for irrational rotations

Source: Dominik Kwietniak, MathOverflow question 355860 (2020).
https://mathoverflow.net/questions/355860/possible-birkhoff-spectra-for-irrational-rotations
Credit: @Skywardeyes

The question asks whether the spectrum can consist of the two endpoints and
whether it can be the full interval. Corollary C of Gabriel Fuhrmann's
https://arxiv.org/abs/2512.13309 gives the full interval for every irrational
rotation. Its other example has a gap at zero, which leaves open the
possibility that the two endpoints are the entire spectrum.
-/

namespace OMA.S_mo_355860

open Filter MeasureTheory

/-- A copy of Cantor space of positive Lebesgue measure on the unit circle. -/
def FatCantor (C : Set UnitAddCircle) : Prop :=
  Nonempty (C ≃ₜ (ℕ → Bool)) ∧ 0 < volume C

/-- Limits along increasing observation times, over all starting points. -/
def spectrum (α : ℝ) (C : Set UnitAddCircle) : Set ℝ :=
  {y | ∃ (x : UnitAddCircle) (times : ℕ → ℕ), StrictMono times ∧
    Tendsto (fun k => birkhoffAverage ℝ (fun z => z + (α : UnitAddCircle))
      (C.indicator fun _ => (1 : ℝ)) (times k + 1) x) atTop (nhds y)}

/-- The two existence questions at the end of the post have independent witnesses. -/
theorem main :
    (∃ (α : ℝ) (C : Set UnitAddCircle), Irrational α ∧ FatCantor C ∧
      spectrum α C = {0, (volume C).toReal}) ∧
    (∃ (α : ℝ) (C : Set UnitAddCircle), Irrational α ∧ FatCantor C ∧
      spectrum α C = Set.Icc 0 (volume C).toReal) := by
  sorry

end OMA.S_mo_355860
