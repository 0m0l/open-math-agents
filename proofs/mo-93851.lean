import OMAStatements.S_mo_93851
import Mathlib
open OMA.S_mo_93851
theorem OMA.solution : type_of% @OMA.S_mo_93851.main := by
  refine ⟨fun x y z w hy hx hz hw => by simp_all, fun y z w hy hz hw => by simp_all, fun ⟨F, hF⟩ => ?_⟩
  have he := hF (MvPolynomial.X 1)
  have hq : Ideal.Quotient.mk J (MvPolynomial.X 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  rw [hq, ← map_zero (Ideal.Quotient.mk J), hF, eq_comm] at he
  simp [restrict] at he
  rw [Ideal.Quotient.eq_zero_iff_mem, K, Ideal.mem_span_singleton] at he
  have := Polynomial.natDegree_le_of_dvd he Polynomial.X_ne_zero
  norm_num at this
