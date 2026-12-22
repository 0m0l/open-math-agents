import OMAStatements.S_mo_359527
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open OMA.S_mo_359527 MeasureTheory

private lemma green_hasDerivAt (φ χ h : ℝ → ℝ) (b x : ℝ)
    (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ) (hh : Continuous h) :
    HasDerivAt (greenIntegral φ χ h b) (greenDerivIntegral φ χ h b x) x := by
  have hφh : Continuous (fun y => φ y * h y) := hφ.continuous.mul hh
  have hχh : Continuous (fun y => χ y * h y) := hχ.continuous.mul hh
  have hI1 : HasDerivAt (fun t => ∫ y in (0 : ℝ)..t, φ y * h y) (φ x * h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφh.intervalIntegrable 0 x)
      (hφh.stronglyMeasurableAtFilter volume (nhds x)) hφh.continuousAt
  have hI2 : HasDerivAt (fun t => ∫ y in t..b, χ y * h y) (-(χ x * h x)) x :=
    intervalIntegral.integral_hasDerivAt_left (hχh.intervalIntegrable x b)
      (hχh.stronglyMeasurableAtFilter volume (nhds x)) hχh.continuousAt
  have hterm1 := (hχ x).hasDerivAt.mul hI1
  have hterm2 := (hφ x).hasDerivAt.mul hI2
  have hadd := hterm1.add hterm2
  have hval :
      deriv χ x * (∫ y in (0 : ℝ)..x, φ y * h y) + χ x * (φ x * h x) +
        (deriv φ x * (∫ y in x..b, χ y * h y) + φ x * -(χ x * h x)) =
      greenDerivIntegral φ χ h b x := by
    dsimp only [greenDerivIntegral]
    ring
  rw [← hval]
  exact hadd

theorem OMA.solution : type_of% @OMA.S_mo_359527.main := by
  refine ⟨fun φ χ h b x hφ hχ hh => green_hasDerivAt φ χ h b x hφ hχ hh, ?_⟩
  intro φ χ h u b z lam hφ hχ hh hu heq x
  have h1 : HasDerivAt (greenIntegral φ χ h b) (greenDerivIntegral φ χ h b x) x :=
    green_hasDerivAt φ χ h b x hφ hχ hh
  have hfun : greenIntegral φ χ h b = fun t => u t / (z - lam) := funext heq
  have h2 : HasDerivAt (fun t => u t / (z - lam)) (deriv u x / (z - lam)) x :=
    (hu x).hasDerivAt.div_const (z - lam)
  rw [hfun] at h1
  exact h1.unique h2
