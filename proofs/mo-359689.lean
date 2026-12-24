import OMAStatements.S_mo_359689
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Fin.VecNotation

namespace OMA_Helpers

open Polynomial

private lemma unit_poly_eval_const {k : Type} [Field k] (u : (Polynomial k)ˣ) :
    ∃ a : k, a ≠ 0 ∧ u.1 = C a := by
  have hdeg : u.1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  refine ⟨u.1.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  intro h0
  have hu0 : u.1 = 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
  exact u.ne_zero hu0

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_359689.main := by
  have hiff : ∀ (k : Type) [Field k] (c : Fin 4 → kˣ),
      (∃ u : Fin 4 → (Polynomial k)ˣ,
        (u 0).1.eval 1 = (c 0 : k) * (u 1).1.eval 0 ∧
        (u 1).1.eval 1 = (c 1 : k) * (u 2).1.eval 0 ∧
        (u 2).1.eval 1 = (c 2 : k) * (u 3).1.eval 0 ∧
        (u 3).1.eval 1 = (c 3 : k) * (u 0).1.eval 0) ↔
      c 0 * c 1 * c 2 * c 3 = 1 := by
    intro k _ c
    constructor
    · rintro ⟨u, h0, h1, h2, h3⟩
      obtain ⟨a0, ha0, hu0⟩ := OMA_Helpers.unit_poly_eval_const (u 0)
      obtain ⟨a1, ha1, hu1⟩ := OMA_Helpers.unit_poly_eval_const (u 1)
      obtain ⟨a2, ha2, hu2⟩ := OMA_Helpers.unit_poly_eval_const (u 2)
      obtain ⟨a3, ha3, hu3⟩ := OMA_Helpers.unit_poly_eval_const (u 3)
      rw [hu0, hu1, Polynomial.eval_C, Polynomial.eval_C] at h0
      rw [hu1, hu2, Polynomial.eval_C, Polynomial.eval_C] at h1
      rw [hu2, hu3, Polynomial.eval_C, Polynomial.eval_C] at h2
      rw [hu3, hu0, Polynomial.eval_C, Polynomial.eval_C] at h3
      apply Units.ext
      change (c 0 : k) * (c 1 : k) * (c 2 : k) * (c 3 : k) = 1
      have hprod : (c 0 : k) * (c 1 : k) * (c 2 : k) * (c 3 : k) * a0 = 1 * a0 := by
        calc (c 0 : k) * (c 1 : k) * (c 2 : k) * (c 3 : k) * a0
            = (c 0 : k) * ((c 1 : k) * ((c 2 : k) * ((c 3 : k) * a0))) := by ring
          _ = (c 0 : k) * ((c 1 : k) * ((c 2 : k) * a3)) := by rw [← h3]
          _ = (c 0 : k) * ((c 1 : k) * a2) := by rw [← h2]
          _ = (c 0 : k) * a1 := by rw [← h1]
          _ = a0 := h0.symm
          _ = 1 * a0 := (one_mul a0).symm
      exact mul_right_cancel₀ ha0 hprod
    · intro hmon
      let mkU (a : kˣ) : (Polynomial k)ˣ := Units.map Polynomial.C.toMonoidHom a
      refine ⟨![mkU 1, mkU (c 0)⁻¹, mkU ((c 0 * c 1)⁻¹), mkU ((c 0 * c 1 * c 2)⁻¹)], ?_, ?_, ?_, ?_⟩
      · simp [mkU]
      · simp [mkU, mul_assoc]
      · simp [mkU, mul_assoc]
      · have hc3 : (c 3 : k) = ((c 0 * c 1 * c 2)⁻¹ : kˣ) := by
          have : c 3 = (c 0 * c 1 * c 2)⁻¹ := eq_inv_of_mul_eq_one_right hmon
          exact congrArg Units.val this
        simp [mkU, hc3]
  refine ⟨hiff, ?_⟩
  let c2 : ℚˣ := Units.mk0 2 (by norm_num)
  refine ⟨![c2, 1, 1, 1], ?_⟩
  rw [hiff ℚ]
  intro h
  have hval : (2 : ℚ) = 1 := by
    have := congrArg Units.val h
    simpa [c2] using this
  norm_num at hval
