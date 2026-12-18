import OMAStatements.S_mse_5113277

open OMA.S_mse_5113277
open MeasureTheory
open scoped ENNReal

namespace OMA.P_mse_5113277

def velocity (t : ℝ) (_ : Space) (i : Fin 3) : ℝ :=
  if i = 0 then t else 0

def pressure (_ : ℝ) (x : Space) : ℝ :=
  -x 0

lemma spatialDeriv_const (j : Fin 3) (c : ℝ) (x : Space) :
    spatialDeriv j (fun _ => c) x = 0 := by
  simp [spatialDeriv]

lemma spatialDeriv_pressure (t : ℝ) (i : Fin 3) (x : Space) :
    spatialDeriv i (pressure t) x = if i = 0 then -1 else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [spatialDeriv, pressure, deriv_neg'']
  · simp [spatialDeriv, pressure, hi, Function.update_of_ne (Ne.symm hi)]

lemma solves (ν : ℝ) : SmoothUnforced ν velocity pressure := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simpa [velocity, hi] using
        (contDiff_fst : ContDiff ℝ _ (Prod.fst : ℝ × Space → ℝ)).contDiffOn
    · simpa [velocity, hi] using
        (contDiff_const : ContDiff ℝ _ (fun _ : ℝ × Space => (0 : ℝ))).contDiffOn
  · exact ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd).neg.contDiffOn
  · intro x
    ext i
    simp [velocity]
  · intro t _ x
    simp [velocity, spatialDeriv_const]
  · intro t _ x i
    have hsecond (j : Fin 3) :
        spatialDeriv j (spatialDeriv j (fun y => velocity t y i)) x = 0 := by
      have hfirst :
          spatialDeriv j (fun y => velocity t y i) = fun _ => 0 := by
        funext y
        exact spatialDeriv_const j (velocity t y i) y
      rw [hfirst, spatialDeriv_const]
    simp only [hsecond, Finset.sum_const_zero, mul_zero, zero_sub, spatialDeriv_pressure]
    by_cases hi : i = 0 <;> simp [velocity, hi, spatialDeriv_const, deriv_id'']

lemma energy_at_one : energy velocity 1 = ∞ := by
  have hvol : (volume : Measure Space) Set.univ = ∞ := by
    rw [← Set.pi_univ (Set.univ : Set (Fin 3)), volume_pi_pi]
    simp [Real.volume_univ, Finset.prod_const]
  have hdensity (x : Space) :
      ENNReal.ofReal (∑ i : Fin 3, velocity 1 x i ^ 2) = 1 := by
    norm_num [velocity, Fin.sum_univ_three]
  simp only [energy, hdensity, lintegral_const, one_mul, hvol]

end OMA.P_mse_5113277

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5113277.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos OMA.P_mse_5113277.velocity OMA.P_mse_5113277.pressure
    (OMA.P_mse_5113277.solves 1)
  have hOne := hC 1 zero_le_one
  rw [OMA.P_mse_5113277.energy_at_one] at hOne
  exact (not_lt_of_ge le_top) hOne
