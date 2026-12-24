import OMAStatements.S_mo_409448
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_409448.main := by
  intro d ω Dω hderiv hcont hsym
  constructor
  · intro x j
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hlin (y : Fin d → ℝ) :
        Dω y j x = ∑ i : Fin d, x i * Dω y i (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hsym y j i]
    have hω : Continuous (fun y : Fin d → ℝ => ω y j) :=
      continuous_iff_continuousAt.mpr fun y => (hderiv y j).continuousAt
    have hline : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hc : Continuous (fun t : ℝ =>
        ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) := by
      refine (hω.comp hline).add (continuous_id.mul (continuous_finsetSum _ fun i _ => ?_))
      exact continuous_const.mul (((hcont i).comp hline).clm_apply continuous_const)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s * ω (s • x) j)
          (ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have htx : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using ht.smul_const x
      have hωt : HasDerivAt (fun s : ℝ => ω (s • x) j) (Dω (t • x) j x) t :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • x) (l := fun z => ω z j)
          t (hderiv (t • x) j) htx
      rw [hlin] at hωt
      simpa only [one_mul] using! ht.mul hωt
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  · intro U μ f hU hf
    refine setIntegral_congr_fun hU fun x hx => ?_
    exact Finset.sum_congr rfl fun j _ => congrArg abs (hf x hx j)
