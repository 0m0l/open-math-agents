import OMAStatements.S_mo_214734
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open OMA.S_mo_214734

theorem OMA.solution : type_of% @OMA.S_mo_214734.main := by
  intro d F V x t hpde hnorm hmixed hVdiff
  have hFt : ∀ y : Fin d → ℝ, deriv (fun τ => F y τ) t = -V y t := by
    intro y
    rw [hpde y, hnorm y, Real.sqrt_one, mul_one]
  have hterm : ∀ i : Fin d,
      HasDerivAt (fun τ => (partialSpace (fun y => F y τ) x i) ^ 2)
        (-(2 * (partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i))) t := by
    intro i
    have hpart_neg :
        partialSpace (fun y => deriv (fun τ => F y τ) t) x i =
          -partialSpace (fun y => V y t) x i := by
      simp only [partialSpace, hFt]
      exact (hVdiff i).hasDerivAt.neg.deriv
    have hgi : HasDerivAt (fun τ => partialSpace (fun y => F y τ) x i)
        (-partialSpace (fun y => V y t) x i) t := by
      rw [← hpart_neg]
      exact hmixed i
    have hsq : HasDerivAt (fun τ => (partialSpace (fun y => F y τ) x i) ^ 2)
        ((-partialSpace (fun y => V y t) x i) * partialSpace (fun y => F y t) x i +
          partialSpace (fun y => F y t) x i * (-partialSpace (fun y => V y t) x i)) t := by
      have hfun : (fun τ => (partialSpace (fun y => F y τ) x i) ^ 2) =
          (fun τ => partialSpace (fun y => F y τ) x i * partialSpace (fun y => F y τ) x i) :=
        funext fun τ => sq _
      rw [hfun]
      exact hgi.mul hgi
    have hval :
        (-partialSpace (fun y => V y t) x i) * partialSpace (fun y => F y t) x i +
          partialSpace (fun y => F y t) x i * (-partialSpace (fun y => V y t) x i) =
        -(2 * (partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i)) := by
      ring
    rw [← hval]
    exact hsq
  have hsum :
      HasDerivAt (fun τ => gradSq F x τ)
        (∑ i : Fin d,
          -(2 * (partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i))) t := by
    simpa only [gradSq] using HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  have hhalf :
      HasDerivAt (fun τ => (1 / 2 : ℝ) * gradSq F x τ)
        (- ∑ i : Fin d, partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i) t := by
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    have hval :
        (1 / 2 : ℝ) *
            ∑ i : Fin d,
              -(2 * (partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i)) =
          - ∑ i : Fin d, partialSpace (fun y => F y t) x i * partialSpace (fun y => V y t) x i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [← hval]
    exact hmul
  refine ⟨hhalf, ?_⟩
  rw [hhalf.deriv, neg_eq_zero]
