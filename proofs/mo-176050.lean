import OMAStatements.S_mo_176050
import Mathlib

open Real Set
open OMA.S_mo_176050

theorem OMA.solution : type_of% @OMA.S_mo_176050.main := by
  let u (x : ℝ) := Real.sin (π*x)
  let v (x : ℝ) := Real.cos (π*x)
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => π*y) π x := by
    simpa using (hasDerivAt_id x).const_mul π
  have hu (x : ℝ) : HasDerivAt u (π * v x) x := by
    convert (Real.hasDerivAt_sin (π*x)).comp x (hd x) using 1 <;> first | rfl | ring
  have hv (x : ℝ) : HasDerivAt v (-(π * u x)) x := by
    convert (Real.hasDerivAt_cos (π*x)).comp x (hd x) using 1 <;> first | rfl | ring
  have hdu : deriv u = fun x => π * v x := funext fun x => (hu x).deriv
  have hu2 (x : ℝ) : deriv (deriv u) x = -(π ^ 2) * u x := by
    rw [hdu, ((hv x).const_mul π).deriv]
    ring
  have heig : IsDirichletEigenfunction u := by
    refine ⟨?_, by simp [u], by simp [u], ?_, -(π^2), fun x _ => hu2 x⟩
    · dsimp [u]
      fun_prop
    · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [show u (1/2) = Real.sin (π/2) by dsimp [u]; ring_nf]
      rw [Real.sin_pi_div_two]
      norm_num
  refine ⟨u,u,heig,heig,?_⟩
  intro h
  obtain ⟨μ, hμ⟩ := h.2.2.2.2
  let g : ℝ → ℝ := fun x => u x * u x
  have hgd : deriv g = fun x => 2 * π * (u x * v x) := by
    funext x
    have h' := ((hu x).mul (hu x)).deriv
    change deriv g x = _ at h'
    rw [h']
    ring
  have hgd2 (x : ℝ) : deriv (deriv g) x = 2 * π^2 * (v x^2 - u x^2) := by
    have h' := (((hu x).mul (hv x)).const_mul (2*π)).deriv
    change deriv (fun y => 2 * π * (u y * v y)) x = _ at h'
    rw [hgd, h']
    ring
  have hc : IsClosed {x : ℝ | 2 * π^2 * (v x^2 - u x^2) = μ * g x} := by
    apply isClosed_eq <;> dsimp [u,v,g] <;> fun_prop
  have hsub : Ioo (0 : ℝ) 1 ⊆ {x : ℝ | 2 * π^2 * (v x^2 - u x^2) = μ * g x} := by
    intro x hx
    change 2 * π^2 * (v x^2 - u x^2) = μ * g x
    rw [← hgd2]
    exact hμ x hx
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have heq : 2 * π^2 * (v 0^2 - u 0^2) = μ * g 0 :=
    closure_minimal hsub hc h0
  simp [u,v,g,Real.pi_ne_zero] at heq
