import OMAStatements.S_mo_467697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467697.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K C0 C1 C2 _ _ _ _ _ _ _ _ _ _ d0 d1 h
    intro h0 h1 h2
    have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := LinearMap.range_le_ker_iff.mpr h
    have a := LinearMap.finrank_range_add_finrank_ker d0
    have b := LinearMap.finrank_range_add_finrank_ker d1
    have c := Submodule.finrank_quotient_add_finrank ((LinearMap.range d0).comap (LinearMap.ker d1).subtype)
    have e := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have f := Submodule.finrank_quotient_add_finrank (LinearMap.range d1)
    simp only [h0, h1, h2]
    omega
  · intro K _ n hn sl
    refine ⟨?_, ?_⟩
    · intro X _ Y _
      simp only [sl, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sub]
      rw [Matrix.trace_mul_comm, sub_self]
    · have hs : Function.Surjective (Matrix.traceLinearMap (Fin n) K K) := by
        intro a
        refine ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ a, ?_⟩
        simp
      have a := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) K K)
      rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, ← pow_two] at a
      simp only [sl]
      omega
  · intro K _ n g X hX
    rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul, hX]
