import OMAStatements.S_mo_409448
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open OMA.S_mo_409448 MeasureTheory

namespace OMA.P_mo_409448

private lemma pi_eq_sum_single {d : ℕ} (x : Fin d → ℝ) :
    x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_eq_sum {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (x : Fin d → ℝ) :
    L x = ∑ i : Fin d, x i * L (Pi.single i (1 : ℝ)) := by
  conv_lhs => rw [pi_eq_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

end OMA.P_mo_409448

theorem OMA.solution : type_of% @OMA.S_mo_409448.main := by
  intro d ω Dω hDω hDω_cont hclosed
  constructor
  · intro x j
    have hray : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • x) x t := by
      intro t
      simpa using (hasDerivAt_id t).smul_const x
    have hcomp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ω (s • x) j) (Dω (t • x) j x) t := by
      intro t
      exact (hDω (t • x) j).comp_hasDerivAt t (hray t)
    have hprod : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s * ω (s • x) j)
          (ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s * ω (s • x) j)
          (1 * ω (t • x) j + t * Dω (t • x) j x) t :=
        (hasDerivAt_id t).mul (hcomp t)
      have heq : 1 * ω (t • x) j + t * Dω (t • x) j x =
          ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ)) := by
        rw [one_mul, OMA.P_mo_409448.clm_apply_eq_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hclosed (t • x) i j]
      rwa [heq] at h1
    have hcont_ray : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have hcont_ω : Continuous (fun t : ℝ => ω (t • x) j) :=
      (continuous_iff_continuousAt.mpr fun y => (hDω y j).continuousAt).comp hcont_ray
    have hcont_sum : Continuous
        (fun t : ℝ => ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) := by
      refine continuous_finset_sum _ fun i _ => ?_
      refine continuous_const.mul ?_
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp
        ((hDω_cont i).comp hcont_ray)
    have hint : IntervalIntegrable
        (fun t : ℝ => ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ)))
        volume 0 1 :=
      (hcont_ω.add (continuous_id.mul hcont_sum)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint
    simpa using hftc
  · intro U μ f hU hf
    refine setIntegral_congr_fun hU fun x hx => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf x hx j]
