import OMAStatements.S_mo_460103
import Mathlib
open MeasureTheory OMA.S_mo_460103

theorem OMA.solution : type_of% @OMA.S_mo_460103.main := by
  intro Ω _ _ _ reg lam u g hu _ hV eig
  let μ := volume.restrict Ω
  have hu2 : MemLp u 2 μ := hu.1
  have hf : MemLp (fun x => lam * u x - V x * u x) 2 μ := (hu2.const_mul lam).sub hV
  apply reg _ hf u g hu
  intro v h hv
  have hv2 : MemLp v 2 μ := hv.1
  have h1 : Integrable (fun x => lam * (u x * v x)) μ := (hu2.integrable_mul hv2).const_mul lam
  have h2 : Integrable (fun x => V x * u x * v x) μ := hV.integrable_mul hv2
  have he := eig v h hv
  simp only [sub_mul, mul_assoc lam]
  rw [integral_sub h1 h2, integral_const_mul]
  linarith
