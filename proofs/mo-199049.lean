import OMAStatements.S_mo_199049
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear

open OMA.S_mo_199049

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199049.main) := by
  intro hbij
  let g0 : HolomorphicGermAtZero :=
    ⟨((fun _ : ℂ => (0 : ℂ)) : Filter.Germ (nhds (0 : ℂ)) ℂ),
      ⟨fun _ => 0, differentiable_const 0, rfl⟩⟩
  let g1 : HolomorphicGermAtZero :=
    ⟨((fun z : ℂ => z) : Filter.Germ (nhds (0 : ℂ)) ℂ),
      ⟨fun z => z, differentiable_id, rfl⟩⟩
  have heval : evalAtZero g0 = evalAtZero g1 := rfl
  have hEq : g0 = g1 := hbij.1 heval
  have hgerm : ((fun _ : ℂ => (0 : ℂ)) : Filter.Germ (nhds (0 : ℂ)) ℂ) =
      ((fun z : ℂ => z) : Filter.Germ (nhds (0 : ℂ)) ℂ) := congrArg Subtype.val hEq
  have hev : (fun _ : ℂ => (0 : ℂ)) =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => z) :=
    Filter.Germ.coe_eq.mp hgerm
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let z : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hdist : dist z 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hz0 : (0 : ℂ) = z := hball hdist
  have hre : (0 : ℝ) = ε / 2 := by
    have := congrArg Complex.re hz0
    simpa [z] using this
  linarith
