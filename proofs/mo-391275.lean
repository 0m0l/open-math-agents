import OMAStatements.S_mo_391275
import Mathlib

open OMA.S_mo_391275

theorem OMA.solution : type_of% @OMA.S_mo_391275.main := by
  let f : Sphere → ℂ := fun x => x.val 0
  have hf : f ∈ V2 := by
    refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro x
    simp [f]
  refine ⟨f, hf, f, hf, ?_⟩
  rintro ⟨A, htr, hA⟩
  let e (j : Fin 3) : Sphere := ⟨fun i => if i = j then 1 else 0, by simp [ite_pow]⟩
  have h0 := hA (e 0)
  have h1 := hA (e 1)
  have h2 := hA (e 2)
  simp [e, f, Pi.mul_apply, Fin.sum_univ_three] at h0 h1 h2 htr
  exact one_ne_zero (by linear_combination h0 + h1 + h2 + htr : (1 : ℂ) = 0)
