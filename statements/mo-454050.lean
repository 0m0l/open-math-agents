import Mathlib

namespace OMA.S_mo_454050

open MeasureTheory

theorem main :
    ∀ {Ω H : Type} [mΩ : MeasurableSpace Ω]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
      (f : Filtration NNReal mΩ)
      (S : ℝ → (H →L[ℝ] H))
      (_hS_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1)
      (_hS_cont : ∀ x : H, Continuous (fun t : ℝ => S t x))
      (F : NNReal → H → H)
      (_hF_meas : Continuous (Function.uncurry F))
      (u : NNReal → Ω → H)
      (_hu_prog : IsStronglyProgressive f u)
      (_hu_int : ∀ (ω : Ω) (T : ℝ), 0 ≤ T →
        IntegrableOn (fun s : ℝ => ‖F s.toNNReal (u s.toNNReal ω)‖) (Set.Ioc 0 T) volume),
      IsStronglyProgressive f (fun (t : NNReal) (ω : Ω) =>
        ∫ s in (0 : ℝ)..(t : ℝ), S ((t : ℝ) - s) (F s.toNNReal (u s.toNNReal ω))) := by
  sorry

end OMA.S_mo_454050
