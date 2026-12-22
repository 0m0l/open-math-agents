import OMAStatements.S_mo_433311
import Mathlib
open OMA.S_mo_433311 Finsupp

theorem OMA.solution : type_of% @OMA.S_mo_433311.main := by
  intro n _
  have I : Function.Injective (@wt n) := fun a b h => Finsupp.ext fun i => by simpa [wt] using congrFun h i
  have S (p : MvPolynomial (Fin n) ℚ) : sequence p = mapDomain wt (AddMonoidAlgebra.coeff p) := rfl
  have P (f : Weight n →₀ ℚ) : AddMonoidAlgebra.coeff (polynomial f) = mapDomain exponent f := by
    simp [polynomial, mapDomain, Finsupp.sum, MvPolynomial.monomial]
  refine ⟨fun p => ⟨fun a => by rw [S, mapDomain_apply I]; rfl, AddMonoidAlgebra.coeff_injective ?_⟩, fun f h => ?_⟩
  · rw [S, P, ← mapDomain_comp, show exponent ∘ wt = id from funext fun a => Finsupp.ext fun i => by simp [exponent, wt], mapDomain_id]
  · rw [S, P, ← mapDomain_comp, mapDomain_congr (g := id) fun w hw => funext fun i => by simp [wt, exponent, h w hw i], mapDomain_id]
