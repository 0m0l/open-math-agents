import OMAStatements.S_arxiv_2607_25760
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25760.main := by
  intro V _ μ W L hsym f g lam nu hne hf hg
  have h := hsym f g
  rw [hf, hg] at h
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  have e1 : (fun x => lam * (f : V → ℂ) x * (g : V → ℂ) x) = fun x => lam * ((f : V → ℂ) x * (g : V → ℂ) x) := by
    funext x; ring
  have e2 : (fun x => (f : V → ℂ) x * (nu * (g : V → ℂ) x)) = fun x => nu * ((f : V → ℂ) x * (g : V → ℂ) x) := by
    funext x; ring
  rw [e1, e2, integral_const_mul, integral_const_mul] at h
  have : (lam - nu) * (∫ x, (f : V → ℂ) x * (g : V → ℂ) x ∂μ) = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) hne
  · exact h1
