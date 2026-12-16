import OMAStatements.S_mo_187855
import Mathlib.Analysis.Calculus.Deriv.Add

-- Problem: Wronskian derivative identity and Abel's identity (MathOverflow 187855)
-- Upstream: statements/mo-187855.lean (OMA.S_mo_187855.main)
-- Credit: @yhay81

open OMA.S_mo_187855

theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hfd hgd
  have hderiv : deriv (wronskian f g) x =
      f x * deriv (deriv g) x - deriv (deriv f) x * g x := by
    have h1 : HasDerivAt (fun t => f t * deriv g t)
        (deriv f x * deriv g x + f x * deriv (deriv g) x) x :=
      hf.hasDerivAt.mul hgd.hasDerivAt
    have h2 : HasDerivAt (fun t => deriv f t * g t)
        (deriv (deriv f) x * g x + deriv f x * deriv g x) x :=
      hfd.hasDerivAt.mul hg.hasDerivAt
    have hsub : HasDerivAt (wronskian f g)
        ((deriv f x * deriv g x + f x * deriv (deriv g) x) -
          (deriv (deriv f) x * g x + deriv f x * deriv g x)) x :=
      h1.fun_sub h2
    rw [hsub.deriv]
    ring
  refine ⟨?_, ?_, hderiv, ?_⟩
  · unfold wronskian; ring
  · unfold wronskian; ring
  · intro p q hfeq hgeq
    rw [hderiv]
    unfold wronskian
    linear_combination f x * hgeq - g x * hfeq
